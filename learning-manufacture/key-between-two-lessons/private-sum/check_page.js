/* Offline functional test for the inline script. No layout assertions. */
const assert=require("node:assert/strict"), fs=require("node:fs"), vm=require("node:vm");
const code=fs.readFileSync("replay.html","utf8").split("<script>")[1].split("</script>")[0];
let edges=0;
function element(){
 return {children:[],clientWidth:660,clientHeight:160,dataset:{},
  setAttribute(k,v){this[k]=v},appendChild(c){this.children.push(c)},
  getContext(){return new Proxy({}, {get:(_,key)=>(...v)=>{
    if(key==="lineTo"){assert.ok(v.every(Number.isFinite));edges++}
  }})}};
}
const dom={},buttons=['wide','same','fit'].map(p=>({...element(),dataset:{preset:p}}));
const context={window:{addEventListener(){},devicePixelRatio:1},document:{
  getElementById(id){return dom[id]??=element()}, createElement:element,querySelectorAll:()=>buttons
}};
vm.createContext(context);
vm.runInContext(code,context);
let tests=0;
const evaluate=cmd=>vm.runInContext(cmd,context);
function check(){
 const rows=evaluate('calculate(timings)');
 assert.equal(rows.map(r=>r.sum).join(''),'0112');
 assert.equal(rows[1].p1,rows[2].p1);
 assert.equal(rows[1].p2,rows[2].p2);
 assert.ok(dom.status.textContent.includes('Same public current'));
 for(const r of rows)assert.ok(dom.results.innerHTML.includes(r.f.toFixed(7)));
 tests++;
 return rows;
}
for(const btn of buttons){
 btn.onclick();const rows=check();
 if(btn.dataset.preset==='fit'){
  const reference=[[.764706688430,.799607909561,3.35152408857],[1,.901524088565,3.35152408857],
                   [1,.901524088565,3.35152408857],[1.14281464356,.901524088565,3.28262724894]];
  for(let i=0;i<4;i++)[rows[i].f,rows[i].p1,rows[i].p2].forEach((v,k)=>assert.ok(Math.abs(v-reference[i][k])<1e-10));
 }
}
const controls=dom.sliders.children.map(e=>e.children[0]);
for(let i=0;i<256;i++){
 controls.forEach((s,j)=>{s.value=Number(s.min)+((i>>(j*2))&3)/3*(Number(s.max)-Number(s.min));s.oninput()});
 check()
}
assert.ok(edges>1000);
console.log("PASS ",tests,"presets and slider cases, all four analog output pairs in each");
console.log("PASS  Calibrated dates agree with high-precision reference within 1e-10");
console.log("Node DOM and canvas stubs only. No browser layout test.");
