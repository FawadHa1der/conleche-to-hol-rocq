// Offline checks for the example formulas and controls. No browser or external packages.
const fs = require('node:fs'), assert = require('node:assert/strict'), vm=require("node:vm");
const html=fs.readFileSync(require('node:path').join(__dirname,'explore.html'),'utf8'), ids=new Map();
for(const [tag,id] of html.matchAll(/<[^>]+ id="([^"]+)"[^>]*>/g)){
  assert(!ids.has(id));ids.set(id,{value: (tag.match(/value="(\d+)"/)||[])[1]});
}
const el=id=>{assert(ids.has(id),id);return ids.get(id)};
const ctx = {document:{getElementById:el}};
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0],ctx);
assert.equal(el('atoms').textContent,'3,221,225,474');
assert.equal(el("fuel").textContent,197);
let counts=0;
for(let d=0; d<=10; d++){
  el("depth").value=d;
  let diff=0;
  for(let i=0; i<=d+2; i++) for(let j=0;j<=d+2;j++) for(let k=0;k<=d+2;k++){
    el("x").value=i;el("y").value=j;el("z").value=k;
    el("x").oninput();
    const sep=el('difference').textContent.includes('different');
    assert.equal(sep,i===d+2 && j===1 && k===0);diff+=+sep; counts++;
  }
  assert.equal(diff,1);
  el('show').onclick();assert.match(el('difference').textContent,/different/);
}
for(let p=0;p<=8;p++){el("p").value=p;el("p").oninput();assert.equal(el('value').textContent,'a = b = c = '+(p+1))}
let g=1;
for(let m=1;m<=40;m++){
  el('copies').value=m;el('copies').oninput();g=2*g+2;
  assert.equal(el('atoms').textContent,(g+4).toLocaleString("en-US"));
  assert.equal(el('fuel').textContent,6*m+17);
  assert.doesNotMatch(el("plot").innerHTML,/NaN|undefined|Infinity/);
}
console.log("Verified",counts,"triples, 9 triangle settings, 11 witness buttons and 40 cost settings");
