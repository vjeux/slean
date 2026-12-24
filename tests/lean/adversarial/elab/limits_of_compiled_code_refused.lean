/-!
Test (spec 006 FR16, spec 046 FR14, FR17): what Lean's compiler refuses for its runtime, refused with the same words: two
constructors with 1,024 bytes of other fields, one past the 1,023 that lean.h allows, and one with fields at tag 244, past the
243 that an object's header can hold beside the runtime's own kinds. (The last makes a hundred errors, where Lean stops.)
-/

structure TooWide where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28
    w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55
    w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w72 w73 w74 w75 w76 w77 w78 w79 w80 w81 w82
    w83 w84 w85 w86 w87 w88 w89 w90 w91 w92 w93 w94 w95 w96 w97 w98 w99 w100 w101 w102 w103 w104 w105 w106 w107
    w108 w109 w110 w111 w112 w113 w114 w115 w116 w117 w118 w119 w120 w121 w122 w123 w124 w125 w126 w127 : UInt64)

/-- 127 fields of 8 bytes, and 8 of one. -/
structure TooWideByOne where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28
    w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55
    w56 w57 w58 w59 w60 w61 w62 w63 w64 w65 w66 w67 w68 w69 w70 w71 w72 w73 w74 w75 w76 w77 w78 w79 w80 w81 w82
    w83 w84 w85 w86 w87 w88 w89 w90 w91 w92 w93 w94 w95 w96 w97 w98 w99 w100 w101 w102 w103 w104 w105 w106 w107
    w108 w109 w110 w111 w112 w113 w114 w115 w116 w117 w118 w119 w120 w121 w122 w123 w124 w125 w126 : UInt64)
  (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)

inductive TooMany where
  | c0 (x : Nat) | c1 (x : Nat) | c2 (x : Nat) | c3 (x : Nat) | c4 (x : Nat) | c5 (x : Nat) | c6 (x : Nat)
  | c7 (x : Nat) | c8 (x : Nat) | c9 (x : Nat) | c10 (x : Nat) | c11 (x : Nat) | c12 (x : Nat) | c13 (x : Nat)
  | c14 (x : Nat) | c15 (x : Nat) | c16 (x : Nat) | c17 (x : Nat) | c18 (x : Nat) | c19 (x : Nat) | c20 (x : Nat)
  | c21 (x : Nat) | c22 (x : Nat) | c23 (x : Nat) | c24 (x : Nat) | c25 (x : Nat) | c26 (x : Nat) | c27 (x : Nat)
  | c28 (x : Nat) | c29 (x : Nat) | c30 (x : Nat) | c31 (x : Nat) | c32 (x : Nat) | c33 (x : Nat) | c34 (x : Nat)
  | c35 (x : Nat) | c36 (x : Nat) | c37 (x : Nat) | c38 (x : Nat) | c39 (x : Nat) | c40 (x : Nat) | c41 (x : Nat)
  | c42 (x : Nat) | c43 (x : Nat) | c44 (x : Nat) | c45 (x : Nat) | c46 (x : Nat) | c47 (x : Nat) | c48 (x : Nat)
  | c49 (x : Nat) | c50 (x : Nat) | c51 (x : Nat) | c52 (x : Nat) | c53 (x : Nat) | c54 (x : Nat) | c55 (x : Nat)
  | c56 (x : Nat) | c57 (x : Nat) | c58 (x : Nat) | c59 (x : Nat) | c60 (x : Nat) | c61 (x : Nat) | c62 (x : Nat)
  | c63 (x : Nat) | c64 (x : Nat) | c65 (x : Nat) | c66 (x : Nat) | c67 (x : Nat) | c68 (x : Nat) | c69 (x : Nat)
  | c70 (x : Nat) | c71 (x : Nat) | c72 (x : Nat) | c73 (x : Nat) | c74 (x : Nat) | c75 (x : Nat) | c76 (x : Nat)
  | c77 (x : Nat) | c78 (x : Nat) | c79 (x : Nat) | c80 (x : Nat) | c81 (x : Nat) | c82 (x : Nat) | c83 (x : Nat)
  | c84 (x : Nat) | c85 (x : Nat) | c86 (x : Nat) | c87 (x : Nat) | c88 (x : Nat) | c89 (x : Nat) | c90 (x : Nat)
  | c91 (x : Nat) | c92 (x : Nat) | c93 (x : Nat) | c94 (x : Nat) | c95 (x : Nat) | c96 (x : Nat) | c97 (x : Nat)
  | c98 (x : Nat) | c99 (x : Nat) | c100 (x : Nat) | c101 (x : Nat) | c102 (x : Nat) | c103 (x : Nat) | c104 (x : Nat)
  | c105 (x : Nat) | c106 (x : Nat) | c107 (x : Nat) | c108 (x : Nat) | c109 (x : Nat) | c110 (x : Nat)
  | c111 (x : Nat) | c112 (x : Nat) | c113 (x : Nat) | c114 (x : Nat) | c115 (x : Nat) | c116 (x : Nat)
  | c117 (x : Nat) | c118 (x : Nat) | c119 (x : Nat) | c120 (x : Nat) | c121 (x : Nat) | c122 (x : Nat)
  | c123 (x : Nat) | c124 (x : Nat) | c125 (x : Nat) | c126 (x : Nat) | c127 (x : Nat) | c128 (x : Nat)
  | c129 (x : Nat) | c130 (x : Nat) | c131 (x : Nat) | c132 (x : Nat) | c133 (x : Nat) | c134 (x : Nat)
  | c135 (x : Nat) | c136 (x : Nat) | c137 (x : Nat) | c138 (x : Nat) | c139 (x : Nat) | c140 (x : Nat)
  | c141 (x : Nat) | c142 (x : Nat) | c143 (x : Nat) | c144 (x : Nat) | c145 (x : Nat) | c146 (x : Nat)
  | c147 (x : Nat) | c148 (x : Nat) | c149 (x : Nat) | c150 (x : Nat) | c151 (x : Nat) | c152 (x : Nat)
  | c153 (x : Nat) | c154 (x : Nat) | c155 (x : Nat) | c156 (x : Nat) | c157 (x : Nat) | c158 (x : Nat)
  | c159 (x : Nat) | c160 (x : Nat) | c161 (x : Nat) | c162 (x : Nat) | c163 (x : Nat) | c164 (x : Nat)
  | c165 (x : Nat) | c166 (x : Nat) | c167 (x : Nat) | c168 (x : Nat) | c169 (x : Nat) | c170 (x : Nat)
  | c171 (x : Nat) | c172 (x : Nat) | c173 (x : Nat) | c174 (x : Nat) | c175 (x : Nat) | c176 (x : Nat)
  | c177 (x : Nat) | c178 (x : Nat) | c179 (x : Nat) | c180 (x : Nat) | c181 (x : Nat) | c182 (x : Nat)
  | c183 (x : Nat) | c184 (x : Nat) | c185 (x : Nat) | c186 (x : Nat) | c187 (x : Nat) | c188 (x : Nat)
  | c189 (x : Nat) | c190 (x : Nat) | c191 (x : Nat) | c192 (x : Nat) | c193 (x : Nat) | c194 (x : Nat)
  | c195 (x : Nat) | c196 (x : Nat) | c197 (x : Nat) | c198 (x : Nat) | c199 (x : Nat) | c200 (x : Nat)
  | c201 (x : Nat) | c202 (x : Nat) | c203 (x : Nat) | c204 (x : Nat) | c205 (x : Nat) | c206 (x : Nat)
  | c207 (x : Nat) | c208 (x : Nat) | c209 (x : Nat) | c210 (x : Nat) | c211 (x : Nat) | c212 (x : Nat)
  | c213 (x : Nat) | c214 (x : Nat) | c215 (x : Nat) | c216 (x : Nat) | c217 (x : Nat) | c218 (x : Nat)
  | c219 (x : Nat) | c220 (x : Nat) | c221 (x : Nat) | c222 (x : Nat) | c223 (x : Nat) | c224 (x : Nat)
  | c225 (x : Nat) | c226 (x : Nat) | c227 (x : Nat) | c228 (x : Nat) | c229 (x : Nat) | c230 (x : Nat)
  | c231 (x : Nat) | c232 (x : Nat) | c233 (x : Nat) | c234 (x : Nat) | c235 (x : Nat) | c236 (x : Nat)
  | c237 (x : Nat) | c238 (x : Nat) | c239 (x : Nat) | c240 (x : Nat) | c241 (x : Nat) | c242 (x : Nat)
  | c243 (x : Nat) | c244 (x : Nat)
