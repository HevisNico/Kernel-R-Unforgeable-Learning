/* Run the page's actual script with stand-ins for its DOM controls. Node 18+. */
const fs = require('node:fs'), path = require('node:path'), assert = require('node:assert/strict')
const code = fs.readFileSync(path.join(__dirname,'replay.html'),'utf8').split('<script>')[1].split('</script>')[0]
function node() {
  const links={}, items=[]
  return {innerHTML:'', items, textContent:'', setAttribute(k,v){this[k]=v},
    querySelector(k) {return links[k] ??= node()},
    appendChild(n){items.push(n)},
    querySelectorAll(q){assert.equal(q,'button');return this.querySelector('.bits').items}}
}
const sections=[node(),node()],nav=[node(),node(),node()],ids={}
const document={getElementById(i){return ids[i] ??=node()},createElement:node,
    querySelectorAll(q){if(q==='section')return sections;assert.equal(q,'nav button');return nav}}
const f = new Function('document',code+'\n return {run,data}')
const {run,data} = f(document)
const ref=run(0,0)
let passed=0
for(let x=0;x<64;x++){
  const a=run(x,0),b=run(x,1),c=run(x,2)
  assert.ok(a.passed && a.snapshot===b.snapshot && [a,b,c].every(r=>r.count===1376))
  assert.deepEqual(a.log,ref.log)
  assert.deepEqual(a.doses,ref.doses)
  assert.equal(c.passed,Boolean(b.log[data.read]))
  assert.equal(c.passed,x>=60)
  assert.deepEqual(a.log.slice(data.read+2),b.log.slice(data.read+2))
  passed+=c.passed
}
for(let k=0;k<3;k++){
  nav[k].onclick();assert.ok(nav[k]['aria-pressed'])
  assert.ok(ids.status.innerHTML.startsWith(k===0?'<b>Identical':'<b>Different'))
}
for(const s of sections)for(const b of s.querySelectorAll('button')){
 const v=b.textContent;b.onclick();assert.notEqual(b.textContent,v);b.onclick()
}
console.log('Page script | all 192 replays checked, '+passed+' earlier passes, 3 modes and 12 input buttons. DOM stand-ins, no visual test.')
