"""Attach the existing Kernel R SKY130 inverter to each exit latch.

Two optional readout stages and their loads are on the same VDD as the cell.
The load is on the output of the inverter. No ideal source reads the latch.
"""
from pathlib import Path
import argparse
import numpy as np
from paired import NAMES, PLAN, PERIOD, FIRST, build
from spice_engine import transient


def buffer_deck(circuit,pdk,seed,plan,noisy):
    # Export b to a named net on the parent. Keep the two original instances
    # and add the devices after them. Record the inverter outputs as well.
    text=build(circuit,pdk,seed,plan,noisy=noisy)
    assert text.count(" ms mr mb mx ta=0 ")==1
    text=text.replace(" ms mr mb mx ta=0 "," b ms mr mb mx ta=0 ")
    names=list(NAMES)
    added=[]
    for p in (1,2):
        token=f" ms{p} mr{p} mb{p} mx{p} rport "
        assert text.count(token)==1
        text=text.replace(token,f" exit{p}"+token)
        text=text.replace(f"v(x{p}.b)",f"v(exit{p})")
        names[names.index(f"x{p}.b")]=f"exit{p}"
        added.extend([f"xread{p} exit{p} late{p} vdd 0 inv",f"cread{p} late{p} 0 10f"])
        names.append(f"late{p}")
    assert text.endswith("\n.end")
    text=text[:-5]+" v(late1) v(late2)\n"+"\n".join(added)+"\n.end"
    return text,names


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("circuit",type=Path)
    parser.add_argument("pdk",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--seed",type=int,required=True)
    parser.add_argument("--reverse",action="store_true")
    parser.add_argument("--noise",action="store_true")
    a=parser.parse_args()
    plan=[(d,3-p if a.reverse else p) for d,p in PLAN]
    deck,names=buffer_deck(a.circuit.resolve(),a.pdk.resolve(),a.seed,plan,a.noise)
    data,log=transient(deck,(FIRST+len(plan))*PERIOD,200e-9,names,a.seed)
    for p in (1,2):
        data[f"x{p}.b"]=data.pop(f"exit{p}")
    np.savez_compressed(a.output,**data,seed=a.seed,step=200,plan=np.array(plan),
                        load=10,noisy=a.noise,exit_only=True,buffered=True)
    print("Completed",a.output,"points",len(data["time"]))
    print("\n".join(x for x in log if "ngspice-" in x or "warning" in x.lower())[:1200])


if __name__=="__main__":
    main()
