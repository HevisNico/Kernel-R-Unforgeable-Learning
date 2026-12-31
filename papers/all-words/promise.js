"use strict";

// Finite checks for Correct only on the promise. Run with node promise.js.
// All examples use exact small integers. No package or network is needed.
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function range(n) {
    return Array.from({length: n}, (_, i) => i);
}
function mod(a, p = 3) {
    return (a % p + p) % p;
}
function parity(n) {
    let v = 0;
    for (; n; n >>>= 1) v ^= n & 1;
    return v;
}
const decode = (u, v) => u ? 2 : v;

function logicalTests() {
    const bits = [0, 1];
    const J = (a, b, c) => a + b + c === 1;
    for (const word of range(8)) {
        const x = range(3).map(i => (word >> i) & 1);
        let fillings = 0;
        for (const w of range(64)) {
            const r = range(3).map(i => (w >> i) & 1);
            const h = range(3).map(i => (w >> (i+3)) & 1);
            if (J(...r) && r.every((v, j) => J(v, 1-x[j], h[j]))) ++fillings;
        }
        check(fillings === x.reduce((a, b) => a+b), "clause witnesses");
        for (const sign of [-1, 1]) {
            const total = sign*x.reduce((a, b) => a+b);
            check((mod(total) === 0) === x.every(t => t === x[0]), "copier");
            check((mod(total-sign) === 0) === J(...x), "one true");
        }
    }
    for (const bit of bits) {
        check(decode(0, bit) === bit && decode(1, bit) === 2, "surplus edge");
    }
    console.log("All 8 clauses, 64 potential fills each, both signs and the surplus edge agree.");
}

function relays() {
    // Enumerate all permitted second-edge values, reconstruct the full
    // path, and compare the endpoint relation with the intended one.
    let count = 0;
    for (const ell of range(14).map(i => i+3))
    for (const sign of [-1, 1])
    for (const c of range(3))
    for (const terminal of ["link", "surplus", "output"]) {
        const lastSign = ell % 2 ? -sign : sign;
        const offsets = terminal === "link" ? range(3) :
            terminal === "output" ? [0] : [lastSign === 1 ? 1 : 0];
        for (const atZero of offsets) {
            const gamma = sign === 1 ? 1 : 0;
            const a = Array(ell).fill(0);
            a[1] = mod(-c-gamma);
            let u = gamma;
            for (let i=2; i<ell-1; ++i) u = mod(-u);
            a[ell-1] = mod(-u-atZero);
            for (const second of [0, 1]) {
                const x = [0, mod(-second-a[1]), second];
                for (let i=2; i<ell; ++i) x.push(mod(-x[i]-a[i]));
                const t = mod(sign*(x[1]-c));
                check(t < 2 && second === gamma-sign*t, "relay input");
                for (let i=1; i<ell; ++i) {
                    check(mod(x[i]+x[i+1]+a[i]) === 0, "internal sum");
                }
                check(x[ell] === mod(atZero-lastSign*t), "last slope");
                if (terminal === "surplus") {
                    check(x[ell] < 2 && decode(1, x[ell]) === 2, "sink");
                }
                if (terminal === "output") {
                    const z = 1-t;
                    check((x[ell] === 0) === (z === 1), "output");
                }
                ++count;
            }
        }
    }
    console.log("Paths of lengths 3 to 16. Checked " + count + " endpoint readings.");
}

function smallFlows() {
    // A four-cycle with its incoming edge at vertex zero. At each end of
    // an internal edge the symbol has the same value before signing.
    let trials = 0;
    for (const p of [2, 3]) for (const charge of range(p)) {
        const fills = Array(4).fill(0);
        let full = 0;
        for (const word of range(p**4)) {
            const x = range(4).map(i => Math.floor(word/(p**i)) % p);
            const wrong = range(4).filter(i =>
                mod(x[i]+x[(i+3)%4] + (i === 0 ? charge : 0), p) !== 0);
            if (!wrong.length) ++full;
            if (wrong.length === 1) ++fills[wrong[0]];
            ++trials;
        }
        check(full === (charge ? 0 : p), "cycle feasibility");
        check(fills.every(n => n === (charge ? p : 0)), "moving one defect");
    }
    console.log("Cycle assignments " + trials + ". Only zero charge extends. Each nonzero defect moves to every vertex.");
}
function shiftedBlocks() {
    let count = 0;
    for (let b=1; b<=48; ++b) {
        const members = range(4*b);
        const blocks = [];
        for (const offset of [0, 1, 2]) for (const j of range(b)) {
            blocks.push(range(4).map(i => (offset+4*j+i) % (4*b)));
        }
        const masks = members.map(i => [i]);
        if (b >= 2) for (const i of range(b)) masks.push(range(4).map(j => j*b+i));
        for (const pins of masks) {
            const live = members.filter(i => !pins.includes(i));
            const parts = blocks.map(g => g.filter(i => !pins.includes(i)));
            check(parts.every(g => g.length > 0), "empty block");
            const seen = new Set([live[0]]);
            let old = 0;
            while (old < seen.size) {
                old = seen.size;
                for (const g of parts) {
                    if (g.some(v => seen.has(v))) for (const v of g) seen.add(v);
                }
            }
            check(seen.size === live.length, "disconnected remaining occurrences");
            ++count;
        }
    }
    console.log("Offset blocks with one pin or four spaced pins. Connected cases " + count + ".");
}

function groupTest() {
    const perms = [];
    function generate(prefix, rest) {
        if (!rest.length) {
            let odd = 0;
            for (let i=0; i<5; ++i) for (let j=i+1; j<5; ++j) odd ^= +(prefix[i] > prefix[j]);
            if (!odd) perms.push(prefix);
        }
        for (const x of rest) generate(prefix.concat(x), rest.filter(y => x !== y));
    }
    generate([], range(5));
    const G = range(perms.length);
    check(G.length === 60, "A5");
    const id = 0;
    const index = new Map(perms.map((x, i) => [x.join(""), i]));
    const mul = perms.map(x => perms.map(y => index.get(y.map(i => x[i]).join(""))));
    const inv = G.map(i => mul[i].indexOf(id));
    const cycles = G.filter(x => x && mul[mul[x][x]][x] === id);
    check(cycles.length === 20, "3-cycles");
    const a = cycles[0];
    const A = G.map(x => G.map(y => +cycles.includes(mul[y][inv[x]])));
    const matrixProduct = (X, Y) => G.map(i => G.map(j =>
        G.reduce((s, k) => s+X[i][k]*Y[k][j], 0)));
    const A2 = matrixProduct(A,A), A3 = matrixProduct(A2,A);
    for (const i of G) for (const j of G) {
        check(A3[i][j]-A2[i][j]-20*A[i][j] === 120, "cubic identity");
    }
    for (const x of G) {
        const c = x === id ? 0 : cycles.includes(x) ? 1 : mul[x][x] === id ? 2 : 3;
        check(A2[0][x] === [20,7,8,5][c] && A3[0][x] === [140,147,128,125][c],
              "walk counts");
    }

    let tested = 0;
    for (const x of G) for (const y of G) if (A[x][y]) {
        for (const sign of [1,-1]) {
            const g = sign > 0 ? x : inv[x], h = sign > 0 ? y : inv[y];
            check(G.some(L => {
                const R = inv[mul[L][g]];
                return mul[mul[L][g]][R] === id && mul[mul[L][h]][R] === a;
            }), "adjustable ratio");
            ++tested;
        }
    }
    // X, P', P'', Q', Q'' can be prescribed in the relevant disks.
    // Check the three endpoint calculations independently by substitution.
    for (const x of G) for (const p of G) for (const q of G) {
        const sharedQ = inv[mul[x][p]];
        const first = mul[mul[x][p]][inv[q]];
        check(mul[mul[first][q]][sharedQ] === id, "template 1");
        const sharedP = mul[inv[x]][inv[p]];
        const second = mul[mul[inv[q]][p]][x];
        check(mul[mul[second][sharedP]][q] === id, "template 2");
        const third = inv[mul[p][q]];
        check(mul[mul[third][p]][q] === id, "template 3");
    }
    console.log("A5. All 3600 matrix entries, " + tested + " signed ratios, 216000 triples and all three templates agree.");
}

function treeCheck() {
    // At a shared OR, distinct occurrences in a formal tree can make
    // different choices. Enumerate formal trees including false ones.
    const add = (a,b) => a.map((v,i) => v+b[i]);
    const sub = (a,b) => a.map((v,i) => v-b[i]);
    const zero = [0,0,0];
    let serial = 0;
    function leaf(i, sign) {
        const mult = zero.map((_,j) => +(i === j));
        return {id: ++serial, mult, i, sign};
    }
    function node(kind,l,r) {
        const mult = kind === "and" ? add(l.mult, r.mult) :
            l.mult.map((n,i) => Math.max(n, r.mult[i]));
        return {id: ++serial, kind, l, r, mult};
    }
    const and = (l,r) => node("and",l,r);
    const or = (l,r) => node("or",l,r);
    const x = zero.map((_,i) => leaf(i,true));
    const neg = zero.map((_,i) => leaf(i,false));
    const taut = x.map((g,i) => or(g,neg[i]));
    const shared = or(and(x[0],x[1]),neg[2]);
    const root = or(and(shared,shared),and(neg[1],x[2]));
    function fill(g, target) {
        for (const [i,n] of sub(target,g.mult).entries()) {
            check(n >= 0, "negative padding");
            for (let j=0; j<n; ++j) g = and(g,taut[i]);
        }
        return g;
    }
    const cache = new Map();
    function pad(g) {
        if (!g.kind) return g;
        if (cache.has(g)) return cache.get(g);
        const l = pad(g.l), r = pad(g.r);
        const ans = g.kind === "and" ? and(l,r) : or(fill(l,g.mult),fill(r,g.mult));
        cache.set(g,ans);
        return ans;
    }

    function trees(g) {
        if (!g.kind) return [{g,kids:[]}];
        const l = trees(g.l), r = trees(g.r);
        if (g.kind === "or") return l.concat(r).map(t => ({g,kids:[t]}));
        return l.flatMap(a => r.map(b => ({g,kids:[a,b]})));
    }
    const before = trees(root), after = trees(pad(root));
    function trueAt(t,w) {
        if (!t.g.kind) return Boolean((w >> t.g.i)&1) === t.g.sign;
        return t.kids.every(c => trueAt(c,w));
    }
    for (const w of range(8)) {
        const a = before.filter(t => trueAt(t,w)).length;
        const b = after.filter(t => trueAt(t,w)).length;
        check(a === b, "positive tree multiplicity");
    }
    let cutCount = 0;
    for (const bound of [1,2,3,4,5,6,7]) {
        function verify(g, active, holes) {
            const diff = holes.reduce((v,h) => sub(v,h.mult), g.mult);
            check(diff.every((x,i) => x === active[i]), "gate minus holes");
            ++cutCount;
        }
        function cut(t) {
            let active = t.g.kind ? zero : t.g.mult, holes = [];
            for (const child of t.kids) {
                const part = cut(child);
                active = add(active,part.active);
                holes = holes.concat(part.holes);
            }
            const n = active.reduce((a,b) => a+b);
            if (n < bound) return {active,holes};
            check(n <= 2*bound, "oversized cut");
            verify(t.g,active,holes);
            return {active:zero,holes:[t.g]};
        }
        for (const tree of after) {
            const res = cut(tree);
            verify(tree.g,res.active,res.holes);
        }
    }
    console.log("Trees before/after padding " + before.length + "/" + after.length +
                ". Checked " + cutCount + " piece multisets.");
}
function rectangles() {
    // All two-party rectangles on three-bit strings.
    const n = 8;
    const H = range(n).map(i => range(n).map(j => 1-2*parity(i&j)));
    let tested = 0, best = 0;
    for (const rows of range(1 << n)) {
        const sum = range(n).map(j => H.reduce((a,x,i) => a+((rows >> i)&1)*x[j],0));
        for (const cols of range(1 << n)) {
            const value = sum.reduce((a,b,j) => a+((cols >> j)&1)*b,0);
            best = Math.max(best, Math.abs(value));
            check(value*value <= n**3, "rectangle discrepancy");
            ++tested;
        }
    }
    console.log("Three pairs. Rectangles " + tested + ", largest absolute sum " + best + ".");
}

function treeEndpointTest() {
    // The edges outside a spanning tree of K3,3 have eight ends.
    // Compare the signed criterion with the table of all attainable sums.
    const tree = [[0,3],[0,4],[0,5],[1,3],[2,3]];
    const ends = [1,4,1,5,2,4,2,5];
    const digits = (word,length,p) => range(length).map(i => Math.floor(word/(p**i)) % p);
    let count = 0;
    for (const p of [2,3]) {
        const totals = new Set();
        for (const w of range(p**tree.length)) {
            const sums = Array(6).fill(0);
            const values = digits(w,tree.length,p);
            tree.forEach(([u,v],i) => {
                sums[u] = mod(sums[u]+values[i],p);
                sums[v] = mod(sums[v]+values[i],p);
            });
            totals.add(sums.join(""));
        }
        check(totals.size === p**5, "distinct tree sums");
        for (const w of range(p**ends.length)) {
            const need = [1,0,0,0,0,0];
            const a = digits(w,ends.length,p);
            let signed = 0;
            ends.forEach((v,i) => {
                signed += v < 3 ? a[i] : -a[i];
                need[v] = mod(need[v]-a[i],p);
            });
            check(totals.has(need.join("")) === (mod(signed,p) === 1), "endpoint equation");
            ++count;
        }
    }
    console.log("K3,3. All " + count + " endpoint patterns over the two primes agree with tree sums.");
}

function parityPaths() {
    // An XOR tree built from signed AND/OR gates. Each child is shared.
    // Compare fanout counts in the DAG with the leaf rectangles after unfolding.
    let pairs = 0, leaves = 0;
    for (let t=2; t<=8; ++t) for (const balanced of [false, true]) {
        const input = range(t).map(i => ({i, fanout:0}));
        const gates = [];
        function node(op, left, right, neg=false) {
            ++left.fanout;
            ++right.fanout;
            const g = {op, left, right, neg, fanout:0};
            gates.push(g);
            return g;
        }
        function tree(a) {
            if (a.length === 1) return a[0];
            const cut = balanced ? Math.floor(a.length/2) : 1;
            const x = tree(a.slice(0,cut)), y = tree(a.slice(cut));
            const u = node("and", x, y, true), v = node("and", y, x, true);
            return node("or", u, v);
        }
        const output = tree(input);
        const words = range(1 << t);
        for (const g of input) g.val = words.map(w => (w>>g.i)&1);
        for (const g of gates) g.val = words.map(w => g.op === "or" ?
            (g.left.val[w] | g.right.val[w]) :
            (g.left.val[w] & (g.right.val[w] ^ Number(g.neg))));
        check(words.every(w => output.val[w] === parity(w)), "DAG parity");

        const count = Array(t).fill(0), area = count.slice(), flips = count.slice();
        let Q = 0;
        function visit(g, pos, neg, product) {
            product *= g.fanout || 1;
            check(pos.every(w => g.val[w]) && neg.every(w => !g.val[w]), "rectangle");
            if (!g.op) {
                ++count[g.i];
                area[g.i] += pos.length * neg.length;
                flips[g.i] += pos.filter(w => neg.includes(w ^ (1 << g.i))).length;
                Q = Math.max(Q, product);
                return;
            }
            const a = g.left, b = g.right;
            if (g.op === "or") {
                visit(a, pos.filter(w => a.val[w]), neg, product);
                visit(b, pos.filter(w => !a.val[w]), neg, product);
            } else {
                visit(a, pos, neg.filter(w => !a.val[w]), product);
                const rest = neg.filter(w => a.val[w]);
                if (g.neg) visit(b, rest, pos, product);
                else visit(b, pos, rest, product);
            }
        }
        visit(output, words.filter(parity), words.filter(w => !parity(w)), 1);
        const M = 1 << (t-1);
        const L = count.reduce((a,b) => a+b);
        check(L <= gates.length*Q+1, "fanout products");
        check(area.reduce((a,b) => a+b) === M*M, "partition area");
        check(count.every((c,i) => flips[i] === M && c * area[i] >= M*M),
              "matching area");
        check(count.every(c => M%c === 0) && count.reduce((a,c) => a+M/c,0) === M,
              "reciprocal sum for XOR trees");
        pairs += M*M;
        leaves += L;
    }
    console.log("Parity on 2 to 8 bits. Checked " + pairs + " pairs across " +
                leaves + " leaf rectangles and 14 shared circuits.");
}


logicalTests();
relays();
treeEndpointTest();
smallFlows();
shiftedBlocks();
groupTest();
treeCheck();
rectangles();
parityPaths();
