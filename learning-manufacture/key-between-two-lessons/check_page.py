"""Optional Node.js test. Compare the bundled page's JavaScript to Python.

This is a minimal DOM simulation, not a browser layout test.
"""
import json
from pathlib import Path
import re
import subprocess
from itertools import product
from interval import ordered,attempt

def run():
    html=Path(__file__).with_name("replay.html").read_text()
    ids=re.findall(' id="([^"]+)"',html)
    assert len(set(ids))==len(ids)
    script=re.search(r'<script>(.*?)</script>',html,re.S)[1]
    js=r"""
class Node {
 constructor(){this.children=[];this.className=""}
 append(el){this.children.push(el)}
 replaceChildren(){this.children=[]}
 setAttribute(name,val){this[name]=val}
 focus(){}
}
const els=Object.fromEntries(%s.map(k=>[k,new Node()]));
const document={getElementById:s=>els[s],createElement:t=>new Node()};
""" % json.dumps(ids)
    js+=script
    js+="""
let results=[];
for(let w=0;w<16;w++){
 let x=[3,2,1,0].map(i=>(w>>i)&1);
 results.push([trace(x,false),trace(x,true)]);
}
for(let i=0;i<4;i++){
 els.bits.children[i].onclick();
 if(step!==4*i+2)throw Error('midpoint');
 for(let s=0;s<=16;s++){
   els.slider.oninput({target:{value:s}});
   let grids=els.cards.children.map(c=>c.children[1].children.map(p=>Number(p.className.split(" ").includes("on"))));
   if(grids.length!==2||grids.some(g=>g.length!==24))throw Error('shape');
   let distance=grids[0].filter((v,j)=>v!==grids[1][j]).length;
   if(distance!==(s===4*i+2?6:0))throw Error('distance');
 }
 els.peek.onclick();els.next.onclick();
 if(step!==4*i+3)throw Error('next');
 els.prev.onclick();
 if(step!==4*i+2)throw Error('previous');
 els.after.onclick();
 if(step!==4*i+3)throw Error('after');
 els.end.onclick();
 if(step!==16)throw Error('finish');
}
console.log(JSON.stringify(results));
"""
    out=json.loads(subprocess.run(["node"],input=js,check=True,stdout=subprocess.PIPE,text=True).stdout)
    assert len(out)==16
    for x,pair in zip(product(range(2),repeat=4),out):
        for gated,record in enumerate(pair):
            state=set()
            snapshots=[[0]*24]
            flags=["Start"]
            for i,lesson in enumerate(ordered(x)):
                if gated and not i:
                    flags.append("Omitted")
                else:
                    flags.append("Wrote" if attempt(state,lesson) else "Blocked")
                snapshots.append([int(p in state) for p in range(24)])
            assert snapshots==record["states"] and flags==record["flags"]
            if gated:
                assert list(x)==record["read"]
    print("544 JavaScript state snapshots match Python. All 68 slider and pair settings checked.")
    print("Control logic checked in Node.js with a simulated DOM. Browser layout was not tested.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    run()
