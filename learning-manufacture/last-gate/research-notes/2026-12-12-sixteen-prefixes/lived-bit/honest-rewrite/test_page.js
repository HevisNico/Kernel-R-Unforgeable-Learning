// Test the offline replay with a small DOM stub. Run with Node.js.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const read = name => fs.readFileSync(path.join(__dirname, name), 'utf8');
const example = JSON.parse(read('example.json'));
const script = read('demo.html').split('<script>')[1].split('</script>')[0];
const buttons = [];
const nodes = {};
const document = {
  getElementById(id) {
    return nodes[id] ??= {append(button) { buttons.push(button); }};
  },
  createElement() { return {dataset: {}, setAttribute() {}}; },
  querySelectorAll() { return buttons; }
};
const page = vm.createContext({document});
vm.runInContext(script, page);
assert.deepEqual(JSON.parse(vm.runInContext('JSON.stringify(data)', page)), example);
assert.equal(buttons.length, 6);
for (const program of [0, 1]) {
  const x = example.runs[program];
  for (const [training, target] of [['train_X', x.X], ['train_Y', example.Y]]) {
    const replay = vm.runInContext(
      'data.runs[' + program + '].' + training + '.reduce(step, Array(224).fill(0))', page);
    assert.deepEqual(Array.from(replay).slice(0, 218), target);
  }
  for (const side of [0, 1]) {
    for (const first of [0, 1]) {
      buttons[program].onclick();
      buttons[2 + side].onclick();
      buttons[4 + first].onclick();
      assert.equal(nodes.status.textContent.includes('218 ports match'), program === side);
      assert.equal(nodes.desc.textContent.includes('same read'), side === 1);
      assert.equal(nodes.pulse.textContent.includes('T'), first === 0);
      assert.equal((nodes.ports.innerHTML.match(/class="err"/g) || []).length, Number(program !== side));
      const row = nodes.rows.innerHTML.split('Port 62 · x</td>')[1].split('</tr>')[0];
      assert.deepEqual(row.replace(/<[^>]+>/g, '').split('').map(Number), [0, side ^ first, 1]);
    }
  }
}
console.log('Both training histories reproduced for each program. All eight replay settings passed.');
