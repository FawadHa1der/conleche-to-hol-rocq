// Independent finite search for the least number of samples that
// distinguishes all shallow universe levels on a fixed grid.
import assert from 'node:assert/strict'

function grid(arity, high) {
  let rows = [[]]
  for (let i = 0; i < arity; i++) {
    rows = rows.flatMap(xs => Array.from({length:high+1}, (_, x) => [...xs,x]))
  }
  return rows
}

// Close *evaluation vectors*, with no expression-size cutoff. Appending
// a new vector extends the queue. Every unordered pair is eventually
// processed, using both directions of the noncommutative operation.
function saturate(seeds) {
  const keys = new Set(), queue = []
  function insert(row) {
    const key = row.join(',')
    if (!keys.has(key)) {
      keys.add(key)
      queue.push(row)
    }
  }
  for (const seed of seeds) insert(seed)
  for (let i = 0; i < queue.length; i++) {
    const a = queue[i]
    for (let j = 0; j <= i; j++) {
      const b = queue[j]
      const union = a.map((x, k) => Math.max(x, b[k]))
      insert(union)
      insert(union.map((x, k) => b[k] === 0 ? 0 : x))
      insert(union.map((x, k) => a[k] === 0 ? 0 : x))
    }
  }
  return queue
}

function vectors(points, arity, depth) {
  const seeds = [points.map(() => 0)]
  for (let i = 0; i < arity; i++) seeds.push(points.map(xs => xs[i]))
  const flat = saturate(seeds)
  if (depth === 0) return flat
  assert.equal(depth, 1)
  return saturate([...flat, ...flat.map(row => row.map(x => x + 1))])
}

// Keep a single point for each nonempty support and marked member,
// with one additional all-zero test only at depth one.
function samples(points, depth) {
  const high = depth + 2
  let mask = 0
  for (const [i, xs] of points.entries()) {
    const spike = xs.filter(x => x === high).length === 1 && xs.every(x => x <= 1 || x === high)
    if (spike || (depth === 1 && xs.every(x => !x))) mask |= 1 << i
  }
  return mask
}

// Histogram of exact agreement sets of distinct vectors. Summing over
// supersets gives the number of indistinguishable pairs on *every*
// subset of the grid, including the empty subset.
function collisions(rows, size) {
  assert.ok(size <= 16)
  const counts = new Float64Array(2 ** size)
  for (let i = 0; i < rows.length; i++) for (let j = 0; j < i; j++) {
    let equal = 0
    for (let k = 0; k < size; k++) if (rows[i][k] === rows[j][k]) equal |= 1 << k
    counts[equal]++
  }
  for (let bit = 1; bit < counts.length; bit <<= 1) {
    for (let s = 0; s < counts.length; s++) if (!(s & bit)) counts[s] += counts[s | bit]
  }
  assert.equal(counts[0], rows.length * (rows.length - 1) / 2)
  return counts
}

function test(depth, arity) {
  const points = grid(arity, depth + 2)
  const rows = vectors(points, arity, depth)
  const counts = collisions(rows, points.length)
  const keep = samples(points, depth)
  const sizes = new Uint8Array(counts.length)
  for (let s = 1; s < counts.length; s++) sizes[s] = sizes[s >> 1] + (s & 1)
  assert.equal(sizes[keep], arity * 2 ** (arity - 1) + depth)
  assert.equal(counts[keep], 0)
  // Independently project every vector onto the selected columns.
  const views = rows.map(row => row.filter((_, i) => keep & (1 << i)).join(','))
  assert.equal(new Set(views).size, rows.length)
  let smaller = 0, deletions = 0, optimal = 0
  for (let s = 0; s < counts.length; s++) {
    if (sizes[s] < sizes[keep]) {
      assert.ok(counts[s] > 0)
      smaller++
      if ((s & keep) === s) deletions++
    } else if (sizes[s] === sizes[keep] && counts[s] === 0) {
      optimal++
    }
  }
  assert.equal(deletions, 2 ** sizes[keep] - 1)
  assert.ok(optimal > 0)
  // For two variables the top height matters even if we retain the
  // *whole* lower grid. At depth one test omission of zero separately.
  let lower = 0
  points.forEach((xs, i) => {
    if (xs.every(x => x < depth + 2)) lower |= 1 << i
  })
  const lowMisses = counts[lower]
  assert.equal(lowMisses > 0, arity === 2)
  if (depth === 1) assert.ok(counts[counts.length - 2] > 0)
  return {depth, arity, grid:points.length, vectors:rows.length, pairs:counts[0], lowMisses,
    minimum:sizes[keep], subsets:counts.length, smaller, deletions, optimal}
}

const results = [0,1].flatMap(d => [0,1,2].map(u => test(d,u)))
if (process.argv.includes('--check')) {
  const fields = ['grid','vectors','pairs','lowMisses','minimum','subsets','smaller','deletions','optimal']
  assert.deepEqual(results.map(r => fields.map(key => r[key])), [
    [1, 1, 0, 0, 0, 2, 0, 0, 1],
    [3, 2, 1, 0, 1, 8, 1, 1, 2],
    [9, 6, 15, 2, 4, 512, 130, 15, 4],
    [1, 2, 1, 0, 1, 2, 1, 1, 1],
    [4, 6, 15, 0, 2, 16, 5, 3, 2],
    [16, 52, 1326, 4, 5, 65536, 2517, 31, 4]
  ])
  const total = key => results.reduce((sum, row) => sum + row[key], 0)
  console.log(`Shallow levels passed on ${total('vectors')} vectors, ${total('pairs')} distinct unordered pairs, ${total('subsets')} subsets. All ${total('smaller')} smaller sets failed, including ${total('deletions')} strict subsets of the proposed samples. Minima by depth and arity were 0/1/4 and 1/2/5.`)
} else {
  console.log(JSON.stringify(results, null, 2))
}
