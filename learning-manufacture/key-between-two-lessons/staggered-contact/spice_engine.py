"""One foreground ngspice shared-library run. Use a new process per deck."""
import ctypes as C
import ctypes.util
import numpy as np


class Vector(C.Structure):
    _fields_ = [("name", C.c_char_p), ("kind", C.c_int), ("flags", C.c_short),
                ("real", C.POINTER(C.c_double)), ("complex", C.c_void_p), ("n", C.c_int)]


def transient(deck, stop, step, names, seed):
    lib = C.CDLL(C.util.find_library("ngspice") or "libngspice.so.0")
    log = []
    output = C.CFUNCTYPE(C.c_int, C.c_char_p, C.c_int, C.c_void_p)
    exit_cb = C.CFUNCTYPE(C.c_int,C.c_int,C.c_bool,C.c_bool,C.c_int,C.c_void_p)
    @output
    def line(msg, ident, ptr):
        text = msg.decode(errors="replace")
        if "Reference value" not in text:
            log.append(text)
        return 0
    @exit_cb
    def failure(status, now, quit, ident, ptr):
        log.append("controlled exit "+str(status))
        return 0
    lib.ngGet_Vec_Info.argtypes = [C.c_char_p]
    lib.ngGet_Vec_Info.restype = C.POINTER(Vector)
    lib.ngSpice_Command.argtypes = [C.c_char_p]
    lib.ngSpice_Circ.argtypes = [C.POINTER(C.c_char_p)]
    result = lib.ngSpice_Init(line,None,failure,None,None,None,None)
    if result:
        raise RuntimeError("ngspice initialization")
    def check(code):
        errors = [v for v in log if "error" in v.lower() or "controlled exit" in v.lower()
                  or "aborted" in v.lower() or "timestep too small" in v.lower()]
        if code or errors:
            raise RuntimeError(str((code,errors[:6],log[:12],log[-5:])))
    def command(cmd):
        check(lib.ngSpice_Command(cmd.encode()))
    command("set nomoremode")
    command("set noaskquit")
    if seed:
        command("setseed "+str(seed))
    control = [row.encode() for row in deck.splitlines()]
    words = (C.c_char_p*(len(control)+1))(*control,None)
    check(lib.ngSpice_Circ(words))
    command(f"tran 1u {stop:.12g} 0 {step:.12g}")
    data = {}
    for key in ["time"]+names:
        v = lib.ngGet_Vec_Info(key.encode())
        if not v or not v.contents.real or v.contents.n < 2:
            raise RuntimeError(str((key,log[:20],log[-10:])))
        data[key] = np.ctypeslib.as_array(v.contents.real,shape=(v.contents.n,)).copy()
    check(0)
    if data["time"][-1] < stop-1e-12:
        raise RuntimeError("Incomplete simulation")
    return data, log
