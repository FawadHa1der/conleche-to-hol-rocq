// Evaluate the masked-winner adversary directly from level operations.
// The last ordinary slot doubles as the signal. No Rocq output is read.
import assert from 'node:assert/strict'

const range = n => Array.from({length: n}, (_, i) => i)
const bit = (w, i) => Boolean(w & 2 ** i)
const imax = (x, y) => y === 0 ? 0 : Math.max(x, y)
const weight = xs => xs.filter(Boolean).length
const bump = (xs, z) => xs.reduce((a, x) => Math.max(a, imax(a + 1, x)), z)
const gate = (markers, z) => markers.reduce(imax, z)
let state = 0x9837d
function random(n) {
  state ^= state << 13
  state ^= state >>> 17
  state ^= state << 5
  return Math.floor((state >>> 0) * n / 2 ** 32)
}

function experiment(h, k, samples) {
  const d = h+k+1, b = d + 1, depth = d + 2, high = 2*depth + 1
  const slots = range(d)
  const masks = range(2 ** d).map(w => slots.filter(i => bit(w, i)))
  const edits = []
  let supports = 0
  for (const [w, enabled] of masks.entries()) {
    if (!slots.slice(0, h).some(i => !bit(w, i))) continue
    if (!slots.slice(h, h+k).some(i => bit(w, i))) continue
    supports++
    for (const i of enabled) edits.push({w, i})
  }
  const a = 2 ** h - 1, bMasks = 2 ** k - 1
  assert.equal(supports, 2 * a * bMasks)
  assert.equal(edits.length, a * bMasks + h * (a - 1) * bMasks + k * (bMasks + 1) * a)
  assert.ok(d * 2 ** (d - 1) <= edits.length + d * (2 ** (h+1) + 2 ** (k+1)))

  const cuts = new Int32Array(edits.length + 1)
  const escape = new Set(), visible = new Set()
  let rows = 0, split = 0, ambiguous = 0
  function score(j, u, v) {
    if (v > u && u < high) cuts[j] |= (1 << Math.min(v, high)) - (1 << u)
    if (v > u + depth) escape.add(j)
  }

  function visit(xs, focus) {
    rows++
    const markers = xs.slice(0, h), outsider = Math.max(...xs.slice(h, h+k))
    const peak = Math.max(...xs), price = bump(xs, peak)
    const penalty = gate(markers, d + 2)
    const wrap = z => Math.max(imax(z, outsider), penalty)
    const raw = imax(1 + price, peak)
    const u = wrap(raw)
    const v = Math.max(b, u, gate(markers, xs[d-1]))
    const w = xs.reduce((a, x, j) => x ? a + 2 ** j : a, 0)
    const eligible = markers.includes(0) && outsider > 0
    const unique = xs.indexOf(peak) === xs.lastIndexOf(peak)
    assert.ok(u > b || v <= b)
    score(0, u, v)

    // Evaluate all nested marks, storing the largest and second
    // largest so each maximum with one omitted mark is constant time.
    let first = price, next = price, key = -1
    for (let k = 0; k < masks.length; k++) {
      let value = peak + 1
      for (const j of masks[k]) value = imax(value + 1, xs[j])
      if (value > first) {
        next = first
        first = value
        key = k
      } else next = Math.max(next, value)
    }
    const guards = slots.map(i => 1 + bump(xs, Math.max(...xs.filter((_, j) => i !== j))))
    let disclosed = -1, withoutGuard = 0
    for (let k = 0; k < edits.length; k++) {
      const edit = edits[k], rest = edit.w === key ? next : first
      const y = wrap(imax(Math.max(rest, guards[edit.i]), peak))
      score(k + 1, y, v)
      if (wrap(imax(rest, peak)) !== u) withoutGuard++
      if (y === u) continue
      assert.equal(disclosed, -1)
      assert.equal(y, u - 1)
      assert.equal(edit.w, w)
      assert.equal(xs[edit.i], peak)
      disclosed = k
      visible.add(k)
    }
    assert.equal(disclosed >= 0, eligible && unique)
    assert.equal(withoutGuard, eligible ? weight(xs) : 0)
    if (disclosed >= 0) split++
    if (!unique && withoutGuard > 1) ambiguous++
    if (focus !== undefined) {
      assert.equal(disclosed, focus)
      assert.equal(u, b+1)
      assert.equal(v, b+1)
    }
    return {u, v, raw, outsider}
  }

  const width = d + 4
  if (samples) {
    for (let j = 0; j < samples; ++j)
      visit(slots.map(() => random(2) ? 1 + random(4*high) : 0))
    // Include every tie on a Boolean support.
    for (let w = 0; w < masks.length; ++w) visit(slots.map(i => Number(bit(w, i))))
  } else {
    for (let j = 0; j < width ** d; ++j)
      visit(slots.map(i => Math.floor(j / (width ** i)) % width))
  }

  for (const [k, {w, i}] of edits.entries()) {
    const xs = slots.map(j => Number(bit(w, j)))
    xs[i] = b - weight(xs)
    assert.ok(xs[i] >= 2)
    visit(xs, k)
  }
  // Without the outsider guard the old input already covers the
  // signal. Without the marker penalty the baseline crosses cut b.
  const escapePoint = slots.map(i => i < h ? 1 : i === d-1 ? high : 0)
  const {u, v, raw, outsider} = visit(escapePoint)
  assert.equal(u, b+1)
  assert.equal(v, high)
  assert.ok(raw >= v)
  assert.ok(imax(raw, outsider) <= b && b < v)
  assert.equal(visible.size, edits.length)
  assert.equal(escape.size, edits.length + 1)
  assert.ok(ambiguous > 0)
  const full = (1 << high) - 1
  assert.equal(cuts[0], full ^ (1 << b))
  for (let k = 1; k < cuts.length; ++k) assert.equal(cuts[k], full)
  return {h, k, d, supports, edits: edits.length, rows, split, ambiguous}
}

const results = [
  experiment(1, 1), experiment(1, 2), experiment(2, 1), experiment(2, 2),
  experiment(2, 3, 12000), experiment(3, 2, 12000), experiment(3, 3, 12000),
  experiment(3, 4, 4000), experiment(4, 3, 4000), experiment(4, 4, 2000)
]
console.log(JSON.stringify(results))

if (process.argv.includes('--check')) {
  assert.deepEqual(results, [
    {h: 1, k: 1, d: 3, supports: 2, edits: 3, rows: 347, split: 39, ambiguous: 6},
    {h: 1, k: 2, d: 4, supports: 6, edits: 11, rows: 4108, split: 424, ambiguous: 91},
    {h: 2, k: 1, d: 4, supports: 6, edits: 13, rows: 4110, split: 692, ambiguous: 161},
    {h: 2, k: 2, d: 5, supports: 18, edits: 45, rows: 59095, split: 9665, ambiguous: 2620},
    {h: 2, k: 3, d: 6, supports: 42, edits: 121, rows: 12186, split: 7813, ambiguous: 222},
    {h: 3, k: 2, d: 6, supports: 42, edits: 131, rows: 12196, split: 7840, ambiguous: 223},
    {h: 3, k: 3, d: 7, supports: 98, edits: 343, rows: 12472, split: 9383, ambiguous: 294},
    {h: 3, k: 4, d: 8, supports: 210, edits: 823, rows: 5080, split: 4037, ambiguous: 271},
    {h: 4, k: 3, d: 8, supports: 210, edits: 857, rows: 5114, split: 4053, ambiguous: 269},
    {h: 4, k: 4, d: 9, supports: 450, edits: 2025, rows: 4538, split: 3737, ambiguous: 491}
  ])
}
