// Trial admissions on words padded with zero turns. Compute the
// comparison by executing a left-first work list at actual fuel.
// Only opaque trials with the requested bit true occur here.
import assert from 'node:assert/strict'

const leaf = null
const cache = new Map()
function tree(w,p) {
  const key = w+'0'.repeat(p)
  if (!cache.has(key)) {
    let t = [leaf,leaf]
    for (let i=key.length-1; i>=0; --i)
      t = key[i]==='1' ? [leaf,t] : [t,leaf]
    cache.set(key,[leaf,[t,leaf]])
  }
  return cache.get(key)
}
const timeout = 0, mismatch = 1, success = 2
function ask(w, v, p, f) {
  // Inference on a word of this length must have finished.
  if (f < Math.max(9,w.length+p-18)) return timeout
  return compare(tree(w,p),tree(v,p),f-1)
}
function compare(t,u,budget) {
  const todo = [t,u,budget]
  while (todo.length) {
    const fuel = todo.pop(), b = todo.pop()
    let a = todo.pop()
    if (!a && !b) {
      if (fuel<8) return timeout
    } else if (!a || !b) {
      // Only a fork to the left of the comparison can charge a spine.
      let need=3
      if (a) while ((a = a[1])) ++need
      return fuel<need ? timeout : mismatch
    } else {
      if (fuel<1) return timeout
      todo.push(a[1],b[1],fuel-1,a[0],b[0],fuel-1)
    }
  }
  return success
}

const words = n => n ? words(n-1).flatMap(z => [z+'0',z+'1']) : ['']
const probe = (w,z,p) =>
  ask(w,z.padEnd(w.length,'1'),p,z.length+11) === timeout
const label = (w,k) => {
  const i = w.indexOf('1',k)
  return i<0 ? w : w.slice(0,i+1)
}

function identify(w,k,r,p) {
  let calls = 0, ps = words(k)
  while (r>0) {
    for (const z of ps) {
      ++calls
      if (probe(w,z,p)) {
        let out = z+'1'
        while (out.length<w.length) {
          ++calls
          out += probe(w,out,p) ? '1' : '0'
        }
        return [out,calls]
      }
    }
    ps = ps.map(z => z+'0')
    --r
  }
  const [first,...rest] = [0,1].flatMap(b => ps.map(z => z+b))
  let out = first
  for (const v of rest) {
    ++calls
    if (ask(w,v,p,12+w.length+p)===success) out=v
  }
  return [out,calls]
}

function measure() {
  let games=0, secrets=0, probes=0, pairs=0
  const failures=[]
  for (let r=0; r<=6; ++r) {
    let misses=0, collisions=0, first
    for (let k=0; k<=4; ++k) {
      const n=k+r+1, p=28-r, ws=words(n)
      const cost=(r+2)*2**k-1
      assert.equal(new Set(ws.map(w => label(w,k))).size,cost+1)
      if (r<=4) {
        for (let pad=0;pad<=p;pad++) {
          ++games
          let worst=0
          for (const w of ws) {
            ++secrets
            const [out,calls]=identify(w,k,r,pad)
            assert.equal(out,w)
            worst=Math.max(worst,calls)
          }
          assert.equal(worst,cost)
        }
      }
      // Shortest probe at the boundary p+r=28.
      for (const z of words(k)) for (const w of ws) {
        ++probes
        if (probe(w,z,p)!==w.startsWith(z+'1')) {
          ++misses
          first ??= {w,z}
        }
      }
      // Does one header delay words in two different groups?
      const trees=ws.map(w=>tree(w,p))
      for (const v of trees) {
        const seen = new Set()
        for (let i=0; i<ws.length; ++i) {
          ++pairs
          if (compare(trees[i],v,k+10)===timeout) seen.add(label(ws[i],k))
        }
        if (seen.size>1) ++collisions
      }
    }
    if (r<=4) assert.equal(misses+collisions,0)
    else failures.push({r,misses,collisions,first})
  }
  return {games,secrets,probes,pairs,failures}
}

function emit() {
  console.log('From Stdlib Require Import List.\nFrom LeanPort Require Import Syntax Checker Declarations.')
  console.log('From Joint Require Import ShapeBase BodyChecks PrefixMatchAlias.\nImport ListNotations.')
  console.log('Definition trial t u f := match admit f ds (submit opaque BodyChecks.fresh []')
  console.log('  (statement u true) (gate t 0 true 0 true)) with')
  console.log('  | Decline OutOfFuel => 0 | Reject TypeMismatch => 1 | Accept _ => 2 | _ => 3 end.')
  const print = t => t ? '(fork '+print(t[0])+' '+print(t[1])+')' : 'leaf'
  let i=0
  for (const r of [4,5]) {
    const p=28-r, v='1'.repeat(r+1)
    for (const w of words(r+1)) {
      const y=ask(w,v,p,11)
      console.log('Example control'+i+++' : trial '+print(tree(w,p))+' '+print(tree(v,p))+
        ' 11 = '+y+'. Proof. vm_compute. reflexivity. Qed.')
    }
  }
}

if (process.argv.includes('--emit')) emit()
else {
  const observed=measure()
  assert.deepEqual(observed,{
    games:675, secrets:49662, probes:86614, pairs:7448804,
    failures:[
      {r:5, misses:80, collisions:1984, first:{w:'011111',z:''}},
      {r:6, misses:160, collisions:3968, first:{w:'0111110',z:''}}
    ]
  })
  console.log(JSON.stringify(observed))
}
