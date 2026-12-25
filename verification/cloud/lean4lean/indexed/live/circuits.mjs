// Finite experiments on chronological words and costs. No LeanPort typing
// or declaration checks are simulated. Run with node live/circuits.mjs.
import assert from 'node:assert/strict'

// A non-forwarding row (null) and an absent name both stop the whole
// computation. The first pending name is at the top of the stack.
function run(rows, start) {
  const stack = [start]
  let cost = 0
  while (stack.length) {
    const body = rows[stack.at(-1)]
    if (body == null) break
    stack.pop()
    ++cost
    for (let i=body.length-1; i>=0; --i) stack.push(body[i])
  }
  return [cost, stack.reverse()]
}

function* words(m, k, prefix=[]) {
  yield prefix
  if (prefix.length < k)
    for (let i=0; i<m; ++i) yield* words(m,k,[...prefix,i])
}

// Compare whole sets of singleton costs from one shared table. Equality
// of these families implies equality for every subset of joint targets.
const key = xs => [...new Set(xs)].sort((a,b)=>a-b).join()
const parse = s => s.split(',').map(Number)
function raw(k,n) {
  const profiles = new Set()
  let tables = 0
  function visit(rows) {
    if (rows.length < n) {
      visit([...rows,null])
      for (const w of words(rows.length,k)) visit([...rows,w])
      return
    }
    ++tables
    // Index n is absent, even for the empty table.
    profiles.add(key(Array.from({length:n+1}, (_,i)=>run(rows,i)[0])))
  }
  visit([])
  return {tables,profiles}
}

// Add one gate in any order, with replacement and up to k inputs.
// Equal costs can share a register, so retain only distinct profiles.
function extend(k, profiles) {
  const next = new Set(profiles)
  for (const s of profiles) {
    const xs = parse(s)
    let sums = new Set([0])
    for (let i=0; i<k; ++i) {
      const more = new Set(sums)
      for (const x of xs) for (const y of sums) more.add(x+y)
      sums = more
    }
    for (const y of sums) next.add(key([...xs,1+y]))
  }
  return next
}

// Independently enumerate strictly increasing addition chains by choosing
// exactly k summands in nondecreasing order. The initial weight is 1.
function chains(k,n) {
  const seen = new Set()
  function visit(xs) {
    const s = xs.join()
    if (seen.has(s)) return
    seen.add(s)
    if (xs.length > n) return
    function choose(i,left,sum) {
      if (!left) {
        if (sum > xs.at(-1)) visit([...xs,sum])
        return
      }
      for (let j=i; j<xs.length; ++j) choose(j,left-1,sum+xs[j])
    }
    choose(0,k,0)
  }
  visit([1])
  return seen
}

const previous = [], results = []
for (let k=0; k<=4; ++k) {
  // Put a nested blocker at each position of a full-width call.
  // All earlier empty bodies return, all later calls remain pending.
  for (let i=0; i<k; ++i) {
    const body = Array(k).fill(0)
    body[i] = 2
    assert.deepEqual(run([[],null,[1],body],3),[i+2,[1,...body.slice(i+1)]])
  }
  let profiles = new Set(['0']), peak = 0
  for (let n=0; n<=4; ++n) {
    const dag = raw(k,n)
    assert.deepEqual(dag.profiles,profiles)
    const next = extend(k,profiles)
    const costs = new Set([...profiles].flatMap(parse))
    const [top,second] = [...costs].sort((a,b)=>b-a)
    assert.equal(top,peak)
    if (k && n>=2) {
      assert(!previous[n].has(top))
      for (const d of previous[n]) assert(costs.has(d))
    }
    previous[n] = costs
    if (k<2) {
      const cap = k ? n : Math.min(n,1)
      assert.deepEqual(costs,new Set(Array.from({length:cap+1},(_,i)=>i)))
      assert(profiles.has(key(costs)))
    } else {
      const scaled = new Set([...profiles].map(s=>parse(s).map(d=>(k-1)*d+1).join()))
      assert.deepEqual(scaled,chains(k,n))
      if (n>=2) {
        assert.equal(second,peak-k**(n-2))
        const both = s => parse(s).includes(top) && parse(s).includes(second)
        assert(![...profiles].some(both))
        assert([...next].some(both))
      }
    }
    results.push({k,n,tables:dag.tables,profiles:profiles.size,costs:costs.size,top,second})
    profiles = next
    peak = 1+k*peak
  }
}
console.log(JSON.stringify(results))
