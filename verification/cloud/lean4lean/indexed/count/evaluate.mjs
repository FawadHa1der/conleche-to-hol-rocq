// Independent finite tests of binary forwarding costs. This script
// handles words, arithmetic and graph shapes, not LeanPort typing.
import assert from 'node:assert/strict'

function run(rows, name) {
  const pending = [name]
  let d = 0
  while (pending.length) {
    const i = pending.pop()
    const body = rows[i]
    if (!Array.isArray(body)) return {d, blocked:true}
    d++
    for (let j=body.length-1; j>=0; --j) pending.push(body[j])
  }
  return {d, blocked:false}
}

function* graphs(n, rows=[]) {
  const m = rows.length
  if (m === n) { yield rows; return }
  const choices = ['assumption','outside',[]]
  for (let i=0; i<m; ++i) {
    choices.push([i])
    for (let j=0; j<m; ++j) choices.push([i,j])
  }
  for (const body of choices) yield* graphs(n,[...rows, body])
}

// Include the cost of an absent singleton. With shared tables, the
// entire set of singleton weights must itself be one addition chain.
function checkChain(a) {
  assert.equal(a[0],1)
  for (let i=1; i<a.length; ++i)
    assert(a.slice(0,i).some(y => a.slice(0,i).includes(a[i]-y)))
}
function* chains(n, a=[1]) {
  yield a
  if (a.length>n) return
  const next = new Set()
  for (const x of a) for (const y of a)
    if (x+y>a.at(-1)) next.add(x+y)
  for (const z of next) yield* chains(n,[...a,z])
}
const small = []
for (let n=0; n<=5; ++n) {
  const actual = new Set(), expected = new Set(), prices = new Set()
  let tables = 0, blocked = 0
  for (const g of graphs(n)) {
    ++tables
    const weights = new Set()
    for (let i=0; i<=n; ++i) {
      const q = run(g,i)
      weights.add(q.d+1)
      if (q.blocked) ++blocked
    }
    const a = [...weights].sort((x,y)=>x-y)
    checkChain(a)
    actual.add(a.join())
  }
  for (const a of chains(n)) {
    expected.add(a.join())
    for (const z of a) prices.add(z-1)
  }
  assert.deepEqual(actual,expected)
  const descending = [...prices].sort((x,y)=>y-x)
  assert.equal(descending[0],2**n-1)
  if (n>=2) assert.equal(descending[1],3*2**(n-2)-1)
  small.push({n,tables,blocked,sets:actual.size,descending})
}

// Depth-first enumeration of ascending sums. The simple lower
// bound uses only doubling. The optional tighter bound also uses
// the last four gates for targets coprime to 30.
function search(target, depth, tight=false) {
  if (tight) for (const p of [2,3,5]) assert(target%p)
  const a = [1], lower = [target]
  for (let k=1; k<=depth; ++k) {
    const bound = tight ? ([1,2,3,5][k] ?? 9*2**(k-4)) : 2**k
    lower.push(Math.ceil(target/bound))
  }
  let visits = 0
  function extend(t) {
    ++visits
    const top = a[a.length-1]
    if (top===target) return true
    if (!t) return false
    const limit = Math.max(top+1,lower[t-1])
    for (let i=a.length-1; i>=0 && 2*a[i]>=limit; --i) {
      for (let j=i; j>=0; --j) {
        const x=a[i]+a[j]
        if (x<limit) break
        if (x>target) continue
        a.push(x)
        if (extend(t-1)) return true
        a.pop()
      }
    }
    return false
  }
  const found = extend(depth)
  if (found) checkChain(a)
  return {target, depth, tight, visits, chain:found ? a : null}
}

const results = []
for (const [target,depth] of [[100000,20],[100001,20],[1000000,23],[1000001,24]]) {
  const no = search(target,depth-1)
  assert.equal(no.chain,null)
  results.push(no)
  if (target===1000001) {
    const tighter = search(target,depth-1,true)
    assert.equal(tighter.chain,null)
    results.push(tighter)
    const a = [...results.find(x=>x.target===1000000 && x.chain).chain,1000001]
    checkChain(a)
    assert.equal(a.length,depth+1)
    results.push({target,depth,chain:a})
  } else {
    const yes = search(target,depth)
    assert.equal(yes.chain.length,depth+1)
    results.push(yes)
  }
}
// Build one graph from the shared witness and run all four starts.
const shared = [...results.find(x=>x.target===100000 && x.chain).chain,
  100001,200000,400000,800000,1000000,1000001]
checkChain(shared)
const table = []
for (let i=1; i<shared.length; ++i) {
  const x = shared[i]
  const a = shared.findIndex(y=>y<x && shared.includes(x-y))
  assert(a>=0)
  const b = shared.indexOf(x-shared[a])
  assert(b>=0 && a<i && b<i)
  table.push([a,b].filter(j=>j!==0).map(j=>j-1))
}
assert.equal(table.length,26)
const costs = [100000,100001,1000000,1000001].map(x=>{
  const q = run(table,shared.indexOf(x)-1)
  assert.deepEqual(q,{d:x-1,blocked:false})
  return q.d
})
console.log(JSON.stringify({small,results,sharedRows:table.length,costs}))
