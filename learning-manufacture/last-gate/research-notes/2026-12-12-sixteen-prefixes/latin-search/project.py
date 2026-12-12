"""One-sided polynomial rejection before the exact solver, with no supplied groups."""
from itertools import product
from latin_search import scan, separation, small_conflict, solve


def reject(A, audit=None):
    """True certifies impossibility. False is an abstention."""
    n = len(A)
    counts = [sum(p for _,p,_ in row) for row in A]
    trial = {i:int(2*c>=n) for i,c in enumerate(counts)}
    walk,_,_ = scan(A,trial,{})
    if walk is None:
        return False
    root,closed = small_conflict(A,{},{},trial,sorted(set(walk)))
    if closed:
        return True
    outside = [i for i,c in enumerate(counts)
               if i not in root and 0<c<n and 2*c!=n]
    if audit is not None:
        audit.update(root=root, outside=outside)
    if len(outside)>n.bit_length()-1:
        return False
    # A global solution has to change at least one of these controls.
    for i in root:
        for x in product((0,1), repeat=len(outside)):
            fragment = dict(zip(outside,x))
            fragment[i]=1-trial[i]
            if scan(A,fragment,{})[0] is None:
                return False
    return True


def solve_with_projection(A,stats=None):
    separation(A)  # validate the array, including the Latin property
    if reject(A):
        return None
    return solve(A,stats)


def joint_reject(A, audit=None):
    """Test the entire initial conflict with one outside control at a time."""
    n = len(A)
    counts = [sum(p for _,p,_ in row) for row in A]
    trial = {i:int(2*c>=n) for i,c in enumerate(counts)}
    walk,_,_ = scan(A,trial,{})
    if walk is None:
        return False
    root,closed = small_conflict(A,{},{},trial,sorted(set(walk)))
    if closed:
        return True
    if len(root)+1 > n.bit_length()-1:
        return False
    viable = [bits for bits in product((0,1), repeat=len(root))
              if scan(A,dict(zip(root,bits)),{})[0] is None]
    for i,c in enumerate(counts):
        if i in root or c==0 or c==n:
            continue
        viable = [bits for bits in viable
                  if any(scan(A,dict(zip(root,bits)) | {i:b},{})[0] is None
                         for b in (0,1))]
        if not viable:
            if audit is not None:
                audit.update(root=root,last=i)
            return True
    return False


def solve_joint(A, stats=None):
    separation(A)
    if joint_reject(A) or reject(A):
        return None
    return solve(A,stats)
