import Std.Net.Addr
/-! IPv4 and IPv6 addresses to and from text (stock's src/runtime/uv/net_addr.cpp over libuv's `uv_inet_pton` and
`uv_inet_ntop`): the forms RFC 2373 has and their near misses, every address whose words are 0, 1, ffff or ab,
300,000 strings of the characters addresses are made of, and the machine's own interfaces. -/
open Std.Net
/-- a small generator, the same on every run -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
def main : IO Unit := do
  let v4 := ["1.2.3.4", "255.255.255.255", "0.0.0.0", "1.2.3", "01.2.3.4", "00.0.0.0", "1.2.3.04", "256.1.1.1", "1.2.3.256", "1.2.3.4.5",
    "1..2.3", "", ".", "1.2.3.", ".1.2.3", "1.2.3.4 ", " 1.2.3.4", "1.2.3.4\n", "1.2.3.4\x00", "1.2.3.4%1", "+1.2.3.4", "-1.2.3.4", "0x1.2.3.4", "1,2,3,4",
    "999999999999.1.1.1", "1.2.3.٤", "10.0.0.0", "100.20.3.0", "1234.1.1.1", "0.0.0.00"]
  for s in v4 do IO.println s!"v4 {s.quote}: {(IPv4Addr.ofString s).map toString}"
  let v6 := ["::", "::1", "1::", "2001:db8:0:0:1:0:0:1", "2001:db8::1:0:0:1", "::ffff:1.2.3.4", "::1.2.3.4", "::0.0.0.1", "::0.0.0.2", "::0.1.0.0", "1:0:1:0:1:0:1:0",
    "0:0:1::", "fe80::abcd:ef01", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7::", "::2:3:4:5:6:7:8", ":1", "1:", "1::2::3", "12345::", "1:2:3:4:5:6:7:8:9", "::ffff:1.2.3", "ABCD::ef",
    "::0:0:1", ":::", ":", "", "g::", "::1%", "::1%eth0", "%", "%eth0", "::1%a%b", "fe80::1%\x00", "::1\x00", "1:2:3:4:5:6:1.2.3.4", "1:2:3:4:5:6:7:1.2.3.4", "1:2:3:4:5:1.2.3.4",
    "::1.2.3.4:5", "0001::", "00001::", "0:0:0:0:0:0:0:0", "0:0:0:0:0:0:0:1", "0:0:0:0:0:0:1:0", "0:0:0:0:0:ffff:0:0", "0:0:0:0:0:fffe:1:2", "1:0:0:2:0:0:3:4", "1:0:0:2:0:0:0:3",
    "0:0:0:1:0:0:0:0", "0:1:2:3:4:5:6:7", "1:0:2:3:4:5:6:7", "0:0:2:3:4:5:6:7", "1:2:3:4:5:6:0:0", "::ffff:0:1.2.3.4", "64:ff9b::1.2.3.4",
    "::1%" ++ "".pushn 'x' 100, "0000:0000:0000:0000:0000:0000:0000:0001%z", "0000:0000:0000:0000:0000:ffff:255.255.255.255%z", "0000:0000:0000:0000:0000:ffff:0255.255.255.255%z",
    "1:2:3:4:5:6:7:8:", "::1 ", " ::1", "[::1]"]
  for s in v6 do IO.println s!"v6 {s.quote}: {(IPv6Addr.ofString s).map toString} {(IPv6Addr.ofString s).map (·.segments.toArray)}"
  -- every way to have words that are 0, 1, ffff or another
  let mut h : UInt64 := 0
  let words := #[(0 : UInt16), 1, 0xffff, 0xab]
  for n in [0 : 4 ^ 8] do
    let mut n := n
    let mut a := #[]
    for _ in [0 : 8] do a := a.push words[n % 4]!; n := n / 4
    let addr := IPv6Addr.ofParts a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]!
    let s := toString addr
    h := mixHash h (hash s)
    unless IPv6Addr.ofString s == some addr do IO.println s!"no round trip: {s}"
  IO.println s!"{h}"
  -- strings of the characters addresses are made of
  let chars := "0123456789abcdefABCDEF::::....%".toList.toArray
  let mut s := (7 : UInt64)
  let mut some4 := 0
  let mut some6 := 0
  for _ in [0 : 300000] do
    s := next s
    let len := (s >>> 40).toNat % 14
    let mut t := ""
    for _ in [0 : len] do s := next s; t := t.push chars[(s >>> 40).toNat % chars.size]!
    let a := IPv4Addr.ofString t
    let b := IPv6Addr.ofString t
    if a.isSome then some4 := some4 + 1
    if b.isSome then some6 := some6 + 1
    h := mixHash h (mixHash (hash (a.map toString)) (hash (b.map toString)))
  IO.println s!"{h} {some4} {some6}"
  let ifaces ← interfaceAddresses
  for i in ifaces do
    IO.println s!"{i.name} {i.physicalAddress.octets.toArray} {match i.address with | .v4 a => toString a | .v6 a => toString a} {match i.netMask with | .v4 a => toString a | .v6 a => toString a} {i.isLoopback}"

#eval main
