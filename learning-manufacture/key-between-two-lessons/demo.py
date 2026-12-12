"""Two independent synthetic trials. No key is printed or saved."""
from secrets import token_bytes
from interval import reader
from moments import public_helper, derive, repair
from delayed import new_seed, extract


def run(n):
    # The simulation supplies the common private randomness here.
    sample = token_bytes(n)
    alice = reader(sample)
    bob = list(reader(sample))
    helper = public_helper(alice)
    # Four missing bytes plus six erroneous bytes, reaching the exact bound.
    for i in (0, 7, 40, 63):
        bob[i] = None
    for i in (4, 9, 17, 26, 29, 61):
        bob[i] ^= 0x81
    # In the delayed experiment the observation window closes here.
    seed = new_seed() if n==96 else None
    restored = repair(bob,helper)
    if n==64:
        first_key, second_key = derive(alice)[1], derive(restored)[1]
    else:
        first_key, second_key = extract(alice,seed), extract(restored,seed)
    if alice!=sample or restored!=alice or first_key!=second_key:
        raise RuntimeError("agreement failed")
    print("Bounded byte exposure" if n==64 else "Delayed public seed")
    print(8*n,"order bits |",48*n,"ports per copy |",32*n,"scheduled attempts")
    print("One omitted attempt per gated copy. All learning ports finish full.")
    print("Public helper length",len(helper),"bytes")
    print("Four known erasures and six unknown incorrect bytes corrected.")
    print("Both readers obtained the same",8*len(first_key),"bits.")


if __name__=="__main__":
    print("Discrete M2 simulation with ideal random input")
    run(64)
    run(96)
    print("No key was displayed or written to a file. Python does not guarantee memory erasure.")
