// Independent finite checks for ManyWorld. No proof inputs or generated data.
// Evaluate PeakEdit on the full support (including Y) before the outer imax.
// There are no tall imax guards for the mixed faces in this version.
import assert from 'node:assert/strict'

const max = Math.max
const imax = (a, b) => b === 0 ? 0 : max(a, b)

function trial(k, samples = 0) {
  const d = k + 2, b = d + 1, c = b + 1, H = c + 2
  const M = 0, Y = 1, Z = 2, T = d - 1
  const exterior = (1 << T) - 2
  const masks = [], winners = [], names = ['origin', 'price', 'west', 'east', 'wire']
  // The interior winner concerns M only. Its price can change even with T lit.
  for (let s = 1; s < 1 << d; ++s) {
    if ((s & (1 << Y)) || (s !== 1 && !(s & exterior))) continue
    for (let i = 0; i < d; ++i) if (s & (1 << i)) {
      masks.push(s)
      winners.push(i)
      names.push('high ' + s.toString(2).padStart(d, '0') + '/' + i)
    }
  }
  assert.equal(names.length, (k + 1) * 2 ** k + 2)

  const x = new Uint32Array(d), other = new Uint32Array(d)
  const replies = new Uint32Array(2 * names.length)
  const crossed = new Uint32Array(replies.length)
  const separated = new Uint32Array(names.length)
  let base, out, allowed
  function evaluate(fault = '') {
    let mask = 0, weight = 0, peak = 0, guard = 0, outside = 0
    for (let i = 0; i < d; ++i) {
      if (x[i]) { mask |= 1 << i; weight++ }
      peak = max(peak, x[i])
      if (i !== T && i !== Y) guard = max(guard, x[i])
      if (i !== T && i !== M) outside = max(outside, x[i])
    }
    for (let i = 0; i < d; ++i) {
      other[i] = 0
      for (let j = 0; j < d; ++j) if (i !== j) other[i] = max(other[i], x[j])
    }
    const m = x[M], y = x[Y], z = x[Z], t = x[T]
    const inner = m ? m + 2 : 0
    const full = peak ? peak + weight + 1 : 0
    const outer = imax(full, outside), signal = imax(t, m)
    out = max(b, inner, outer, signal, imax(c, m))
    allowed = !m || (!outside && t > c)
    const core = u => max(fault === 'unguarded' ? u : imax(u, guard), imax(y + c, y))
    const floor = (a, f, g) => max(imax(a, m), imax(f, z), imax(imax(g, t), z))
    const common = floor(b, c, c)
    base = max(common, core(max(inner, outer, signal)))
    // Exact-mask, strict-winner discount before the signal and guard.
    function edit(s, i, discount = 1) {
      if (s === 1)
        return core(max(inner - Number(m > 0), outer, signal))
      const price = mask === s && other[i] < peak ? full - discount : full
      return core(max(inner, imax(price, outside), signal))
    }
    const marker = edit(1 | (1 << Z), M)
    const solo = edit(1 << Z, Z, fault === 'double' ? 2 : 1)
    const both = edit((1 << T) | (1 << Z), Z)
    replies[0] = max(marker, common)
    replies[1] = max(replies[0], 1)
    replies[2] = replies[0]
    replies[3] = max(marker, floor(c, c, c))
    replies[4] = max(solo, floor(c, b, c))
    replies[5] = max(solo, floor(c, c, c))
    replies[6] = max(both, floor(c, 0, b))
    replies[7] = max(both, floor(c, 0, c))
    replies[8] = max(common, core(max(inner, outer)))
    replies[9] = base
    for (let j = 0; j < masks.length; ++j) {
      const s = masks[j]
      replies[10 + 2*j] = s === 1 || mask === s ? max(common, edit(s, winners[j])) : base
      replies[11 + 2*j] = base
    }
  }
  function details() {
    const changes = [], losses = []
    for (let i = 0; i < names.length; ++i) {
      const a = replies[2*i], b = replies[2*i + 1]
      if (a !== b) changes.push([names[i], a, b])
      if (a !== base || b !== base) losses.push(names[i])
    }
    return {x: [...x], base, changes, losses}
  }
  function swap() { const y = x[Y]; x[Y] = x[Z]; x[Z] = y }
  let rows = 0, permitted = 0, most = 0
  function check() {
    evaluate()
    rows++
    let lost = 0, changed = 0
    const stop = 1 << Math.min(out, c + 1)
    for (let j = 0; j < replies.length; j += 2) {
      const a = replies[j], b = replies[j+1]
      if (a !== b) { changed++; separated[j/2]++ }
      if (a !== base || b !== base) lost++
      // Bit r records a <= r < out for 0 <= r <= c.
      if (a <= c && a < out) crossed[j] |= stop - (1 << a)
      if (b <= c && b < out) crossed[j+1] |= stop - (1 << b)
    }
    if (changed > 1) throw Error(JSON.stringify(details()))
    if (!allowed) return
    permitted++
    swap()
    evaluate()
    for (let j = 0; j < replies.length; j += 2)
      if (replies[j] !== base || replies[j+1] !== base) lost++
    if (lost > 2) throw Error(JSON.stringify({lost, swapped: details()}))
    most = max(most, lost)
    swap()
  }

  if (!samples) {
    for (let n = 0; n < (H + 1) ** d; ++n) {
      let w = n
      for (let i = 0; i < d; ++i) { x[i] = w % (H + 1); w = Math.floor(w / (H + 1)) }
      check()
    }
    assert.equal(permitted, (H + 1) ** (d - 1) + H * (H - c))
  } else {
    // One explicit high crossing per winner and five other distinctions.
    check()
    x[M] = 1; check()
    x[T] = c + 1; check()
    x.fill(0); x[Z] = b - 1; check()
    x[T] = 1; x[Z] = b - 2; check()
    for (let j = 0; j < masks.length; ++j) {
      let weight = 0
      for (let i = 0; i < d; ++i) weight += x[i] = (masks[j] >> i) & 1
      x[winners[j]] = c - weight
      check()
    }
    // Repeated zeroes and ones exercise sparse faces and peak ties.
    const values = [0, 0, 0, 1, 1, b-1, b, c, H, 1000000]
    let state = 1234 + k
    for (let n = 0; n < samples; ++n) {
      for (let i = 0; i < d; ++i) {
        state = (Math.imul(state, 1664525) + 1013904223) >>> 0
        x[i] = values[Math.floor(state * values.length / 2**32)]
      }
      check()
    }
  }
  const full = (1 << (c + 1)) - 1
  for (let i = 0; i < names.length; ++i) {
    assert.ok(separated[i] > 0, names[i])
    assert.equal(crossed[2*i], full, names[i])
    const missing = i === 0 ? 0 : i <= 3 ? b : c
    assert.equal(crossed[2*i + 1], full ^ (1 << missing), names[i])
  }
  // All levels must keep the Y ray free even at large signals.
  x.fill(0); x[Y] = 1
  for (const t of [0, 1, H, 1000000]) {
    x[T] = t; evaluate()
    assert.ok(replies.every(r => r === c + 1))
  }
  assert.equal(most, 2)
  console.log(JSON.stringify({k, pairs: names.length, exhaustiveHeight: samples ? null : H,
    samples, rows, permitted, most}))

  if (k !== 2) return
  // Negative controls, each changing just one ingredient.
  x[T] = 0; evaluate('unguarded')
  const first = base
  x[T] = c + 1; evaluate('unguarded')
  assert.ok(base > first)
  const brokenRay = [first, base]
  x.fill(0); x[Z] = b; evaluate('double')
  const double = details()
  assert.equal(double.changes.length, 2)
  x.fill(0); x[M] = 1; evaluate()
  const unrestricted = details()
  assert.equal(allowed, false)
  assert.equal(unrestricted.losses.length, 3)
  assert.equal(x[Y], x[Z]) // swapping orientations doubles this loss
  console.log(JSON.stringify({brokenRay, double, unrestricted}))
}

for (const k of [2, 3, 4]) trial(k)
for (const k of [5, 8]) trial(k, 8192)
