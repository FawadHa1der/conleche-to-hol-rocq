// Finite decision trees for trial admissions. Does shortening the
// common suffix expose any useful information before acceptance?
import assert from 'node:assert/strict'

const leaf = null, fork = (a,b) => [a,b]
const words = n => n ? words(n-1).flatMap(w => [w+'0',w+'1']) : ['']
const wrap = u => fork(leaf,fork(u,leaf))
function code(w, pad) {
  return wrap([...(w+'0'.repeat(pad))].reduceRight((t,c) =>
    c === '0' ? fork(t,leaf) : fork(leaf,t),fork(leaf,leaf)))
}
function trees(n) {
  const out = []
  if (!n) return [leaf]
  for (let i=0; i<n; ++i)
    for (const a of trees(i))
      for (const b of trees(n-i-1)) out.push(fork(a,b))
  return out
}

// Run a fuel-limited product comparison instead of computing the
// price. Visit a right child only if the left comparison returned true.
const timeout = -1, mismatch = 0, equal = 1
function compare(t, u, d, f) {
  if (!t && !u) return f < 8 ? timeout : d ? equal : mismatch
  if (f < 3) return timeout
  if (!t) return mismatch
  if (!u) {
    while ((t = t[1])) if (--f < 3) return timeout
    return mismatch
  }
  const a = compare(t[0],u[0],d,f-1)
  return a === equal ? compare(t[1],u[1],d,f-1) : a
}
function result(t, u, d, f, floor) {
  return f < floor ? timeout : compare(t,u,d,f-1)
}
function guess(n,u) {
  let t = u?.[1]?.[0] ?? leaf, label = ''
  while (label.length < n) {
    const b = t && !t[0] ? 1 : 0
    label += b
    t = t?.[b] ?? leaf
  }
  return label
}

// All distinct useful binary partitions for the sampled trials,
// complementing as necessary so that the first word is in the second part.
let trials = 0, outcomes = 0
function game(n,pad) {
  const ws = words(n), secrets = ws.map(w => code(w,pad))
  const full = (1 << ws.length)-1
  const splits = new Set()
  const floor = Math.max(9,n+pad-18)
  const small = Array.from({length:6},(_,i) => trees(i)).flat()
  const headers = [...small, ...small.map(wrap), ...secrets]
  for (let j=0; j<=n; ++j)
    for (const w of words(j)) headers.push(code(w,0), code(w,30))
  for (const u of headers) for (const d of [true,false]) {
    const label = guess(n,u)
    for (let f=floor; f<=12+n+pad; ++f) {
      ++trials
      const buckets = new Map()
      secrets.forEach((t,i) => {
        ++outcomes
        const r = result(t,u,d,f,floor)
        if (pad >= 28 && label !== ws[i]) assert.equal(r,mismatch)
        buckets.set(r,(buckets.get(r) || 0) | (1 << i))
      })
      if (buckets.has(equal)) assert.equal(buckets.size,ws.length === 1 ? 1 : 2)
      assert.ok(buckets.size <= 2)
      if (buckets.size === 2)
        for (const group of buckets.values()) if (!(group & 1)) splits.add(group)
    }
  }
  if (n) {
    for (let i=0; i<ws.length; ++i)
      assert.ok(splits.has(i ? 1 << i : full ^ 1))
  }
  return minimax(full,[...splits])
}

// Full search over available partitions, memoized by remaining secrets.
// Each singleton test is available, so m-1 is always achievable.
function population(x) {
  let n = 0
  while (x) { x &= x-1; ++n }
  return n
}
function minimax(full,splits) {
  const cache = new Map()
  function solve(set) {
    if (cache.has(set)) return cache.get(set)
    const size = population(set)
    let best = size-1
    const lower = Math.ceil(Math.log2(size))
    for (const cut of splits) {
      if (best === lower) break
      const a = cut & set, b = set ^ a
      if (!a || !b) continue
      best = Math.min(best,1+Math.max(solve(a),solve(b)))
    }
    cache.set(set,best)
    return best
  }
  return solve(full)
}

function emit() {
  // The controls use the public admission function directly. No theorem
  // about its threshold, generator or auxiliary fee enters the script.
  console.log('From Stdlib Require Import List.\nFrom LeanPort Require Import Syntax Checker Declarations.')
  console.log('From Joint Require Import ShapeBase BodyChecks PrefixMatchAlias.\nImport ListNotations.')
  console.log('Definition trial t u f := match admit f ds (submit opaque BodyChecks.fresh []')
  console.log('  (statement u true) (gate t 0 true 0 true)) with')
  console.log('  | Decline OutOfFuel => 0 | Reject TypeMismatch => 1 | Accept _ => 2 | _ => 3 end.')
  const literal = t => t ? '(fork '+literal(t[0])+' '+literal(t[1])+')' : 'leaf'
  let i=0
  for (const pad of [0,27,28,30]) {
    const u = code('11',pad), floor = Math.max(9,pad-16)
    for (const w of words(2)) {
      const t = code(w,pad)
      for (const f of new Set([floor-1,floor,11,12,14+pad])) {
        const y = result(t,u,true,f,floor)+1
        console.log('Example a'+i+++' : trial '+literal(t)+' '+literal(u)+' '+f+
          ' = '+y+'. Proof. vm_compute. reflexivity. Qed.')
      }
    }
  }
}

if (process.argv.includes('--emit')) emit()
else {
  const pads = [0,24,25,26,27,28,29,30]
  const expected = [
    [0,0,0,0,0,0,0,0],
    [1,1,1,1,1,1,1,1],
    [2,2,2,2,2,3,3,3],
    [3,3,3,3,5,7,7,7],
    [4,4,4,7,11,15,15,15]
  ]
  for (let n=0; n<=4; ++n) {
    const costs = pads.map(p => game(n,p))
    assert.deepEqual(costs, expected[n])
    console.log({n, pads, costs})
  }
  assert.deepEqual({trials,outcomes},{trials:352210,outcomes:2540638})
  console.log({trials,outcomes})
}
