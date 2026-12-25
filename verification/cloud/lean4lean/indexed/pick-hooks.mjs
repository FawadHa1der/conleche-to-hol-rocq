// Independent finite checks for the bare-argument obstruction.
// A word is written outside to inside. Stop as soon as the tail is
// exposed. No claims about what the tail subsequently computes.
import assert from 'node:assert/strict'

const nat='Lean.reduceNat', bool='Lean.reduceBool'
const native=n=>n===nat||n===bool
const words=(alphabet,max=2)=>{
  const rows=[[]]
  for(let n=1;n<=max;n++)
    for(const u of rows.filter(w=>w.length===n-1))
      for(const x of alphabet) rows.push([x,...u])
  return rows
}

// Rebuild the syntax after every unfolding, retaining the delayed
// lambda until the next round. The callback sees the actual argument.
function expand(defs,call,tail,limit,fuel) {
  const apply=(w,x)=>w.reduceRight((arg,head)=>({head,arg}),x)
  let term=apply(call,tail)
  for (let i=0;i<limit;i++) {
    let depth=fuel
    if (term.body) {
      if (!depth--) return 'fuel'
      term=apply(term.body,term.arg)
    }
    if (term===tail) return 'tail'
    if (!depth) return 'fuel'
    if (native(term.head) && term.arg.constant) return 'callback'
    term={body:defs.get(term.head),arg:term.arg}
  }
  return 'fuel'
}

// Only chronological positions and costs. The last site may propagate
// a failure from inside a definition. Earlier sites pay their full cost.
function summarize(entries) {
  const costs=new Map()
  function word(w) {
    let rounds=0,stop=null
    for(const n of w) {
      const d=costs.get(n)
      assert.ok(d,'forward reference')
      stop=d.stop===null?null:rounds+d.stop
      rounds+=d.rounds
    }
    return {rounds,stop}
  }
  for (const [n,w] of entries) {
    assert.ok(!costs.has(n),'duplicate name')
    const {rounds,stop}=word(w)
    costs.set(n,{rounds:1+rounds,stop:native(n)?0:stop===null?null:stop+1})
  }
  return word
}

let graphs=0,queries=0,comparisons=0,hidden=0,nested=0,offset=0
for(const ns of [[nat,'X',bool,'Y'],['X',bool,'Y',nat],['X','Y',nat,bool]]) {
  function enumerate(entries) {
    if(entries.length!==ns.length) {
      for(const w of words(ns.slice(0,entries.length)))
        enumerate([...entries,[ns[entries.length],w]])
      return
    }
    const predict=summarize(entries),defs=new Map(entries)
    graphs++
    for(const w of words(ns)) {
      const {rounds,stop}=predict(w)
      if(stop!==null) {
        assert.ok(stop<rounds)
        offset=Math.max(offset,stop)
        if(!native(w.at(-1))) nested++
      } else if(w.some(native)) hidden++
      queries++
      for(const constant of [true,false]) {
        const hit=constant && stop!==null
        const price=hit?stop:rounds
        for(const limit of new Set([0,1,price,price+1,rounds+1]))
          for(const fuel of [0,1,2]) {
            const want=limit<=price||fuel<(hit?Math.min(2,price+1):Math.min(2,price))?
              'fuel':hit?'callback':'tail'
            assert.equal(expand(defs,w,{constant},limit,fuel),want)
            comparisons++
          }
      }
    }
  }
  enumerate([])
}
assert.ok(hidden>0&&nested>0&&offset>1)
assert.throws(()=>summarize([['B',['A']],['A',[]]]),/forward reference/)
assert.throws(()=>summarize([['A',[]],['A',[]]]),/duplicate/)
console.log(JSON.stringify({graphs,queries,comparisons,hidden,nested,offset}))
