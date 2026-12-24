// Finite checks of the promised edit count. Enumerate support bits
// directly, then compare all splits using arbitrary-precision integers.
import assert from 'node:assert/strict'

function direct(h, k) {
  const counts = [0, 0, 0]
  const markers = ((1 << h) - 1) << (1 + k)
  const outside = ((1 << k) - 1) << 1
  for (let mask = 0; mask < (1 << (h + k + 1)); ++mask) {
    if ((mask & markers) === markers || !(mask & outside)) continue
    for (let i = 0; i <= h + k; ++i)
      if (mask & (1 << i)) ++counts[i === 0 ? 0 : i > k ? 1 : 2]
  }
  return counts.map(BigInt)
}

const two = d => 1n << BigInt(d)
function parts(h, k) {
  const a = two(h) - 1n, b = two(k) - 1n
  return [a*b, BigInt(h)*(a-1n)*b, BigInt(k)*(b+1n)*a]
}
const total = (h, k) => parts(h, k).reduce((x, y) => x+y)

let splits = 0, masks = 0
for (let u = 2; u <= 128; ++u) {
  const d = Math.floor(u/2)
  const winners = []
  let best = -1n
  for (let h = 1; h < u; ++h) {
    const k = u-1-h
    ++splits
    if (u <= 17) {
      assert.deepEqual(direct(h, k), parts(h, k))
      masks += 2 ** u
    }
    const score = total(h, k)
    if (score > best) {
      winners.length = 0
      best = score
    }
    if (score === best) winners.push(h)
  }
  assert.deepEqual(winners, [d + Number(u % 2 === 1 && d >= 6)])
  const gain = best - total(d, u-1-d)
  assert.equal(gain, u % 2 === 1 && d >= 6 ? BigInt(d-6)*two(d-1)+2n : 0n)
  if ([2, 11, 12, 13, 15, 17].includes(u))
    console.log({u, h:winners[0], k:u-1-winners[0], best, gain})
}
console.log({splits, masks})
