// Independent finite tests of a hidden input and one fixed output.
// The expression graph uses the four constructors of universe arithmetic
// plus zero. Shared nodes are evaluated in creation order, without Rocq.
import assert from 'node:assert/strict'

const range = n => Array.from({length: n}, (_, i) => i)
const enabled = (w, i) => Boolean(w & (1 << i))

function family(d, withFloor = false) {
  const ops = [], depth = []
  function node(h, evalAt) {
    depth.push(h)
    return ops.push(evalAt) - 1
  }
  const zero = node(0, () => 0)
  const param = i => node(0, (_, xs) => xs[i] ?? 0)
  const succ = a => node(depth[a] + 1, v => v[a] + 1)
  const max = (a, b) => node(Math.max(depth[a], depth[b]), v => Math.max(v[a], v[b]))
  const imax = (a, b) => node(Math.max(depth[a], depth[b]),
    v => v[b] === 0 ? 0 : Math.max(v[a], v[b]))
  const slots = range(d).map(param)
  const peak = slots.reduce(max, zero)
  const bump = z => slots.reduce((y, x) => max(y, imax(succ(y), x)), z)
  const a = bump(peak), raw = succ(a), base = imax(raw, peak)
  const words = range(2 ** d)
  const marks = words.map(w => slots.reduce((y, x, i) =>
    enabled(w, i) ? imax(succ(y), x) : y, succ(peak)))
  const guards = slots.map((_, i) => succ(bump(slots.filter((_, j) => j !== i).reduce(max, zero))))
  const variants = []
  for (const w of withFloor ? words : words.slice(0, -1)) {
    if (withFloor && !enabled(w, d-1)) continue
    if (!w) continue
    const others = marks.filter((_, r) => r !== w).reduce(max, a)
    const unguarded = imax(others, peak)
    for (const i of range(d)) if (enabled(w, i)) {
      const before = max(others, guards[i])
      variants.push({w, i, before, unguarded, input: imax(before, peak)})
    }
  }
  // All inputs depend on the slots alone. Recompute only the output
  // suffix as the final (signal) coordinate runs through its grid.
  const split = ops.length
  const floor = range(d + 1).reduce(succ, zero)
  const output = max(max(base, floor), slots.reduce(imax, param(d)))
  const values = new Int32Array(ops.length)
  function evaluate(xs, start, stop) {
    for (let i = start; i < stop; i++) values[i] = ops[i](values, xs)
  }
  return {base, raw, variants, values, depth: depth[output],
    inputs(xs) { evaluate(xs, 0, split) },
    output(xs) { evaluate(xs, split, ops.length); return values[output] }}
}

// On the observed partitions, solve the finite adaptive decision game.
// Bit zero represents the baseline. All other hypotheses require yes.
function minimax(parts, n) {
  const cost = new Map()
  function solve(group) {
    if (!(group & 1) || group === 1) return 0
    if (cost.has(group)) return cost.get(group)
    let best = Infinity
    for (const p of parts) {
      const l = group & p, r = group & ~p
      if (l && r) best = Math.min(best, 1 + Math.max(solve(l), solve(r)))
    }
    cost.set(group, best)
    return best
  }
  return solve((1 << (n + 1)) - 1)
}

const stats = {variants: [], rows: 0, splits: 0, tiesWithoutGuard: 0, witnesses: 0, games: []}
for (let d = 1; d <= 5; d++) {
  const f = family(d), vs = f.variants, ys = f.values
  const n = d * (2 ** (d - 1) - 1), h = d + 3, high = 2*d + 4
  assert.equal(vs.length, n)
  assert.equal(new Set(vs.map(({w, i}) => w + '/' + i)).size, n)
  assert.equal(f.depth, d + 1)
  stats.variants.push(n)
  f.inputs([])
  assert.equal(ys[f.raw], 1)
  assert.ok(vs.every(v => ys[v.before] === 1 && ys[v.input] === 0))
  if (d === 3) {
    // Removing the exclusion guard makes the two distinct variants
    // at support {0,1} both visible on the tie (1,1,0).
    f.inputs([1, 1, 0])
    assert.deepEqual(vs.filter(v => ys[v.unguarded] !== ys[f.base]).map(v => [v.w, v.i]),
      [[3, 0], [3, 1]])
    assert.ok(vs.every(v => ys[v.input] === ys[f.base]))
  }
  const parts = new Set(), visible = new Set()
  const cuts = Array(n + 1).fill(0), escaped = Array(n + 1).fill(false)
  // Bit b is present iff a sample has input <= b < output.
  function score(index, u, v) {
    if (u < v) cuts[index] |= (1 << v) - (1 << u)
    if (u + f.depth < v) escaped[index] = true
  }

  function test(xs, signals) {
    f.inputs(xs)
    const peak = Math.max(...xs)
    const w = xs.reduce((bits, x, i) => x ? bits | (1 << i) : bits, 0)
    const weight = xs.filter(Boolean).length
    const u = ys[f.base]
    assert.equal(u, peak ? peak + weight + 1 : 0)
    // The first attempt omitted both final imax wrappers. Even at
    // the origin the inputs then cost one, losing the zero cut.
    assert.ok(ys[f.raw] >= 1)
    let changed = -1, naive = 0
    for (let t = 0; t < n; t++) {
      const variant = vs[t], y = ys[variant.input]
      assert.ok(ys[variant.before] >= 1)
      if (ys[variant.unguarded] !== u) naive++
      if (y === u) continue
      assert.equal(changed, -1)
      changed = t
      assert.equal(y, u - 1)
      assert.equal(variant.w, w)
      assert.equal(xs[variant.i], peak)
      assert.equal(xs.indexOf(peak), xs.lastIndexOf(peak))
      visible.add(t)
    }
    const proper = weight > 0 && weight < d
    const unique = xs.indexOf(peak) === xs.lastIndexOf(peak)
    assert.equal(changed >= 0, proper && unique)
    assert.equal(naive, proper ? weight : 0)
    if (naive > 1 && !unique) stats.tiesWithoutGuard += signals.length
    if (changed >= 0) {
      stats.splits += signals.length
      if (d <= 3) parts.add(1 << (changed + 1))
    }
    for (const signal of signals) {
      xs[d] = signal
      const v = f.output(xs)
      assert.equal(v, Math.max(d + 1, u, weight === d ? signal : 0))
      score(0, u, v)
      for (let t = 0; t < n; t++) score(t + 1, ys[vs[t].input], v)
      stats.rows++
    }
  }

  // Include every valuation of height <= h and one high-signal
  // escape control. Exponents in the finite masks stay below 31.
  const signals = range(h + 1)
  for (let q = 0; q < (h + 1) ** d; q++)
    test(range(d).map(i => Math.floor(q / (h + 1) ** i) % (h + 1)), signals)
  test(Array(d).fill(1), [high])
  assert.equal(visible.size, n)
  assert.ok(escaped.every(Boolean))
  const all = (1 << high) - 1
  assert.equal(cuts[0], all ^ (1 << (d + 1)))
  assert.ok(cuts.slice(1).every(bits => bits === all))
  for (const {w, i, input} of vs) {
    const xs = range(d).map(j => Number(enabled(w, j)))
    xs[i] = d + 1 - xs.filter(Boolean).length
    f.inputs(xs)
    assert.equal(ys[input], d + 1)
    assert.equal(f.output(xs), d + 2)
    stats.witnesses++
  }
  if (d <= 3) {
    const cost = minimax(parts, n)
    assert.equal(cost, n)
    stats.games.push(cost)
  }
}
if (process.argv.includes('--check')) {
  assert.deepEqual(stats, {variants: [0, 2, 9, 28, 75], rows: 566856, splits: 196112,
    tiesWithoutGuard: 54902, witnesses: 114, games: [0, 2, 9]})
}
console.log(JSON.stringify(stats))

// In the identification game an extra slot is fixed at two. All
// masks, even full ones, and the final slot as winner are now legal.
const counts = []
let examined = 0
for (let d = 0; d <= 5; d++) {
  const f = family(d + 1, true)
  const target = 2 ** d + d * 2 ** (d-1)
  const visible = new Set()
  assert.equal(f.variants.length, target)
  for (let k = 0; k < 5 ** d; k++) {
    const xs = range(d).map(i => Math.floor(k / (5 ** i)) % 5).concat([2])
    const mask = xs.reduce((w, a, i) => a ? w + 2 ** i : w, 0)
    const high = Math.max(...xs), winner = xs.indexOf(high)
    const unique = winner === xs.lastIndexOf(high)
    f.inputs(xs)
    const price = f.values[f.base]
    assert.equal(price, 1 + high + xs.filter(Boolean).length)
    for (const {w, i, input} of f.variants) {
      const hit = unique && i === winner && w === mask
      assert.equal(f.values[input], price - Number(hit))
      if (hit) visible.add(input)
    }
    examined++
  }
  assert.equal(visible.size, target)
  counts.push(target)
}
console.log(JSON.stringify({identification: counts, examined}))
