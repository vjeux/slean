/-! spec 003 FR29: an object's header has 8 bits for the number of its fields, so that 255 are the most a constructor can
have. Of one with 256 the header said that there are none: the strings in it weren't marked when tasks shared the
object, they counted them without knowing of each other, and `lean` ended with a segmentation fault. slean refuses it
as it does one with more fields: `constructor 'Row256.full' has too many fields`. (engines/slean-oracle/data/
differences.txt lists this file: Lean 4.33 and 4.34 take the constructor.) -/

set_option linter.all false

inductive Row255 where
  | empty
  | full
    (f0 : String) (f1 : String) (f2 : String) (f3 : String) (f4 : String) (f5 : String) (f6 : String)
    (f7 : String) (f8 : String) (f9 : String) (f10 : String) (f11 : String) (f12 : String) (f13 : String)
    (f14 : String) (f15 : String) (f16 : String) (f17 : String) (f18 : String) (f19 : String) (f20 : String)
    (f21 : String) (f22 : String) (f23 : String) (f24 : String) (f25 : String) (f26 : String) (f27 : String)
    (f28 : String) (f29 : String) (f30 : String) (f31 : String) (f32 : String) (f33 : String) (f34 : String)
    (f35 : String) (f36 : String) (f37 : String) (f38 : String) (f39 : String) (f40 : String) (f41 : String)
    (f42 : String) (f43 : String) (f44 : String) (f45 : String) (f46 : String) (f47 : String) (f48 : String)
    (f49 : String) (f50 : String) (f51 : String) (f52 : String) (f53 : String) (f54 : String) (f55 : String)
    (f56 : String) (f57 : String) (f58 : String) (f59 : String) (f60 : String) (f61 : String) (f62 : String)
    (f63 : String) (f64 : String) (f65 : String) (f66 : String) (f67 : String) (f68 : String) (f69 : String)
    (f70 : String) (f71 : String) (f72 : String) (f73 : String) (f74 : String) (f75 : String) (f76 : String)
    (f77 : String) (f78 : String) (f79 : String) (f80 : String) (f81 : String) (f82 : String) (f83 : String)
    (f84 : String) (f85 : String) (f86 : String) (f87 : String) (f88 : String) (f89 : String) (f90 : String)
    (f91 : String) (f92 : String) (f93 : String) (f94 : String) (f95 : String) (f96 : String) (f97 : String)
    (f98 : String) (f99 : String) (f100 : String) (f101 : String) (f102 : String) (f103 : String) (f104 : String)
    (f105 : String) (f106 : String) (f107 : String) (f108 : String) (f109 : String) (f110 : String) (f111 : String)
    (f112 : String) (f113 : String) (f114 : String) (f115 : String) (f116 : String) (f117 : String) (f118 : String)
    (f119 : String) (f120 : String) (f121 : String) (f122 : String) (f123 : String) (f124 : String) (f125 : String)
    (f126 : String) (f127 : String) (f128 : String) (f129 : String) (f130 : String) (f131 : String) (f132 : String)
    (f133 : String) (f134 : String) (f135 : String) (f136 : String) (f137 : String) (f138 : String) (f139 : String)
    (f140 : String) (f141 : String) (f142 : String) (f143 : String) (f144 : String) (f145 : String) (f146 : String)
    (f147 : String) (f148 : String) (f149 : String) (f150 : String) (f151 : String) (f152 : String) (f153 : String)
    (f154 : String) (f155 : String) (f156 : String) (f157 : String) (f158 : String) (f159 : String) (f160 : String)
    (f161 : String) (f162 : String) (f163 : String) (f164 : String) (f165 : String) (f166 : String) (f167 : String)
    (f168 : String) (f169 : String) (f170 : String) (f171 : String) (f172 : String) (f173 : String) (f174 : String)
    (f175 : String) (f176 : String) (f177 : String) (f178 : String) (f179 : String) (f180 : String) (f181 : String)
    (f182 : String) (f183 : String) (f184 : String) (f185 : String) (f186 : String) (f187 : String) (f188 : String)
    (f189 : String) (f190 : String) (f191 : String) (f192 : String) (f193 : String) (f194 : String) (f195 : String)
    (f196 : String) (f197 : String) (f198 : String) (f199 : String) (f200 : String) (f201 : String) (f202 : String)
    (f203 : String) (f204 : String) (f205 : String) (f206 : String) (f207 : String) (f208 : String) (f209 : String)
    (f210 : String) (f211 : String) (f212 : String) (f213 : String) (f214 : String) (f215 : String) (f216 : String)
    (f217 : String) (f218 : String) (f219 : String) (f220 : String) (f221 : String) (f222 : String) (f223 : String)
    (f224 : String) (f225 : String) (f226 : String) (f227 : String) (f228 : String) (f229 : String) (f230 : String)
    (f231 : String) (f232 : String) (f233 : String) (f234 : String) (f235 : String) (f236 : String) (f237 : String)
    (f238 : String) (f239 : String) (f240 : String) (f241 : String) (f242 : String) (f243 : String) (f244 : String)
    (f245 : String) (f246 : String) (f247 : String) (f248 : String) (f249 : String) (f250 : String) (f251 : String)
    (f252 : String) (f253 : String) (f254 : String)

def Row255.of (s : String) : Row255 :=
  if s == "" then .empty else .full
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s

inductive Row256 where
  | empty
  | full
    (f0 : String) (f1 : String) (f2 : String) (f3 : String) (f4 : String) (f5 : String) (f6 : String)
    (f7 : String) (f8 : String) (f9 : String) (f10 : String) (f11 : String) (f12 : String) (f13 : String)
    (f14 : String) (f15 : String) (f16 : String) (f17 : String) (f18 : String) (f19 : String) (f20 : String)
    (f21 : String) (f22 : String) (f23 : String) (f24 : String) (f25 : String) (f26 : String) (f27 : String)
    (f28 : String) (f29 : String) (f30 : String) (f31 : String) (f32 : String) (f33 : String) (f34 : String)
    (f35 : String) (f36 : String) (f37 : String) (f38 : String) (f39 : String) (f40 : String) (f41 : String)
    (f42 : String) (f43 : String) (f44 : String) (f45 : String) (f46 : String) (f47 : String) (f48 : String)
    (f49 : String) (f50 : String) (f51 : String) (f52 : String) (f53 : String) (f54 : String) (f55 : String)
    (f56 : String) (f57 : String) (f58 : String) (f59 : String) (f60 : String) (f61 : String) (f62 : String)
    (f63 : String) (f64 : String) (f65 : String) (f66 : String) (f67 : String) (f68 : String) (f69 : String)
    (f70 : String) (f71 : String) (f72 : String) (f73 : String) (f74 : String) (f75 : String) (f76 : String)
    (f77 : String) (f78 : String) (f79 : String) (f80 : String) (f81 : String) (f82 : String) (f83 : String)
    (f84 : String) (f85 : String) (f86 : String) (f87 : String) (f88 : String) (f89 : String) (f90 : String)
    (f91 : String) (f92 : String) (f93 : String) (f94 : String) (f95 : String) (f96 : String) (f97 : String)
    (f98 : String) (f99 : String) (f100 : String) (f101 : String) (f102 : String) (f103 : String) (f104 : String)
    (f105 : String) (f106 : String) (f107 : String) (f108 : String) (f109 : String) (f110 : String) (f111 : String)
    (f112 : String) (f113 : String) (f114 : String) (f115 : String) (f116 : String) (f117 : String) (f118 : String)
    (f119 : String) (f120 : String) (f121 : String) (f122 : String) (f123 : String) (f124 : String) (f125 : String)
    (f126 : String) (f127 : String) (f128 : String) (f129 : String) (f130 : String) (f131 : String) (f132 : String)
    (f133 : String) (f134 : String) (f135 : String) (f136 : String) (f137 : String) (f138 : String) (f139 : String)
    (f140 : String) (f141 : String) (f142 : String) (f143 : String) (f144 : String) (f145 : String) (f146 : String)
    (f147 : String) (f148 : String) (f149 : String) (f150 : String) (f151 : String) (f152 : String) (f153 : String)
    (f154 : String) (f155 : String) (f156 : String) (f157 : String) (f158 : String) (f159 : String) (f160 : String)
    (f161 : String) (f162 : String) (f163 : String) (f164 : String) (f165 : String) (f166 : String) (f167 : String)
    (f168 : String) (f169 : String) (f170 : String) (f171 : String) (f172 : String) (f173 : String) (f174 : String)
    (f175 : String) (f176 : String) (f177 : String) (f178 : String) (f179 : String) (f180 : String) (f181 : String)
    (f182 : String) (f183 : String) (f184 : String) (f185 : String) (f186 : String) (f187 : String) (f188 : String)
    (f189 : String) (f190 : String) (f191 : String) (f192 : String) (f193 : String) (f194 : String) (f195 : String)
    (f196 : String) (f197 : String) (f198 : String) (f199 : String) (f200 : String) (f201 : String) (f202 : String)
    (f203 : String) (f204 : String) (f205 : String) (f206 : String) (f207 : String) (f208 : String) (f209 : String)
    (f210 : String) (f211 : String) (f212 : String) (f213 : String) (f214 : String) (f215 : String) (f216 : String)
    (f217 : String) (f218 : String) (f219 : String) (f220 : String) (f221 : String) (f222 : String) (f223 : String)
    (f224 : String) (f225 : String) (f226 : String) (f227 : String) (f228 : String) (f229 : String) (f230 : String)
    (f231 : String) (f232 : String) (f233 : String) (f234 : String) (f235 : String) (f236 : String) (f237 : String)
    (f238 : String) (f239 : String) (f240 : String) (f241 : String) (f242 : String) (f243 : String) (f244 : String)
    (f245 : String) (f246 : String) (f247 : String) (f248 : String) (f249 : String) (f250 : String) (f251 : String)
    (f252 : String) (f253 : String) (f254 : String) (f255 : String)

def Row256.of (s : String) : Row256 :=
  if s == "" then .empty else .full
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s s
    s s s s s s s s s s s s s s s s

-- (an error for both, so that both end alike)
example : 1 = 2 := rfl
