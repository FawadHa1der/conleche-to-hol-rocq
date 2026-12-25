// Experiment on projected named rows, independent of Rocq. All forwarding
// rows use one domain. null represents an unrecognized declaration. Rows
// are newest first in env, chronological in batch. Never search past a hit.
import assert from 'node:assert/strict'

const find=(env,n)=>env.find(r=>r.name===n)
const row=(name,...word)=>({name,word})
const seen=(names,w)=>Array.isArray(w) && w.every(x=>names.includes(x))
// Nat is the one representative reserved name in this finite alphabet.
function eligible(env,batch) {
  const names=batch.map(r=>r.name)
  return names.length===new Set(names).size &&
    names.every(n=>n!=='Nat' && !find(env,n))
}

// Brute-force specification: try every ordering of every subset of old
// names. Public guards apply only to new rows. Body lookup at each step
// must have a strictly earlier selected position.
function accepts(env,batch,prior) {
  const names=[]
  for(const n of prior) {
    if(names.includes(n) || !seen(names,find(env,n)?.word)) return false
    names.push(n)
  }
  for(const {name,word} of batch) {
    if(name==='Nat'||find(env,name)||names.includes(name)||!seen(names,word)) return false
    names.push(name)
  }
  return true
}
function* orders(names,prior=[]) {
  yield prior
  for(const n of names) yield* orders(names.filter(m=>m!==n),[...prior,n])
}

// Candidate reader: infer a dependency-closed prior with no unrelated
// names, then pass that order to the existing kind of prefix reader.
function infer(env,batch) {
  if(!eligible(env,batch)) return null
  const added=new Set(batch.map(r=>r.name)), available=new Set()
  const pending=new Set(),done=new Set()
  function visit(n) {
    if(done.has(n)) return true
    if(added.has(n)||pending.has(n)) return false
    pending.add(n)
    const r=find(env,n)
    if(!Array.isArray(r?.word)||!r.word.every(visit)) return false
    pending.delete(n)
    done.add(n)
    return true
  }
  for(const r of batch) {
    if(!Array.isArray(r.word)||!r.word.every(x=>available.has(x)||visit(x))) return null
    available.add(r.name)
  }
  return [...done]
}

const stats={cases:0,orderedTests:0,accepted:0,empty:0,strictSubset:0,ambiguousMinimum:0}
function check(env,batches) {
  const keys=[...new Set(env.map(r=>r.name))]
  const candidates=[...orders(keys)]
  for(const b of batches) {
    stats.cases++
    stats.orderedTests+=candidates.length
    const ok=candidates.filter(ns=>accepts(env,b,ns))
    const ns=infer(env,b)
    assert.equal(ns!==null,ok.length>0)
    if(!ns) continue
    stats.accepted++
    assert.ok(accepts(env,b,ns))
    // Inclusion in every success is stronger than minimum cardinality.
    for(const prior of ok) assert.ok(ns.every(n=>prior.includes(n)))
    if(!ns.length) stats.empty++
    if(ns.length<keys.length) stats.strictSubset++
    if(ok.filter(p=>p.length===ns.length).length>1) stats.ambiguousMinimum++
  }
}

const words=[null,[],['p'],['q'],['r'],['f'],['q','r']]
const choices=[...words,['g'],['f','p'],['p','p'],['missing']]
const batches=[[],[row('p')],[row('Nat')],[row('f'),row('f')]]
for(const word of choices) {
  batches.push([{name:'f',word}])
  for(const v of choices) batches.push([{name:'f',word},{name:'g',word:v}])
}
for(const p of words) for(const q of words) for(const r of words) {
  const env=[{name:'p',word:p},{name:'q',word:q},{name:'r',word:r}]
  check(env,batches)
  check([row('p'),...env],batches)
  check([...env,row('p')],batches)
}

const use=[row('f','p')]
assert.deepEqual(infer([row('p','q'),row('q')],use),['q','p'])
assert.equal(infer([row('p','q'),row('q','p')],use),null)
assert.equal(infer([{name:'p',word:null},row('p')],use),null)
assert.deepEqual(infer([row('p'),{name:'p',word:null}],use),['p'])
assert.deepEqual(infer([row('p','p'),row('q')],[row('f','q')]),['q'])
assert.equal(infer([row('p')],[row('p')]),null)
assert.deepEqual(infer([row('Nat')],[row('f','Nat')]),['Nat'])
assert.equal(infer([],[row('f','g'),row('g')]),null)
// Two independent old calls need both names but neither order is forced.
const independent=[row('p'),row('q')],callBoth=[row('f','q','p')]
assert.ok(accepts(independent,callBoth,['p','q']) && accepts(independent,callBoth,['q','p']))
assert.deepEqual(infer(independent,callBoth),['q','p'])
console.log(JSON.stringify(stats))
