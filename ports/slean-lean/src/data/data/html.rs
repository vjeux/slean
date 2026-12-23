//! Lean/Data/Html/Spec.lean (code point classes) and Lean/Data/Html/CharRef.lean (HTML character
//! references): the HTML standard's named character reference table, kept as Lean keeps it (one
//! string of space-separated name/denotation pairs, parsed once), its binary-search lookup and
//! the numeric references; Lean/Data/Html/Basic.lean (the forest's functions and instances) and
//! Lean/Data/Html/Printer.lean (`render` and its work-item stack).

use lean_obj::LString;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `isControl c`.
#[lean_obj::lean_export("Lean.Html.isControl", boxed)]
pub fn is_control(c: char) -> bool {
    is_control_u(c as u32)
}
fn is_control_u(c: u32) -> bool {
    c <= 0x001F || (0x007F..=0x009F).contains(&c)
}
/// `isAsciiWhitespace c`.
#[lean_obj::lean_export("Lean.Html.isAsciiWhitespace", boxed)]
pub fn is_ascii_whitespace(c: char) -> bool {
    is_ascii_whitespace_u(c as u32)
}
fn is_ascii_whitespace_u(c: u32) -> bool {
    matches!(c, 0x0009 | 0x000A | 0x000C | 0x000D | 0x0020)
}
/// `isNonCharacter c`.
#[lean_obj::lean_export("Lean.Html.isNonCharacter", boxed)]
pub fn is_non_character(c: char) -> bool {
    is_non_character_u(c as u32)
}
fn is_non_character_u(c: u32) -> bool {
    (0xFDD0..=0xFDEF).contains(&c) || (c & 0xFFFE == 0xFFFE && c <= 0x10FFFF)
}

/// `namedCharRefData`: the table of HTML named character references, separated by spaces (a
/// `const`, so that `const-check` reads `lean_consts`' copy of the global from it).
const NAMED_CHAR_REF_DATA: &str = "AElig Æ \
AMP & \
Aacute Á \
Abreve Ă \
Acirc Â \
Acy А \
Afr 𝔄 \
Agrave À \
Alpha Α \
Amacr Ā \
And ⩓ \
Aogon Ą \
Aopf 𝔸 \
ApplyFunction \u{2061} \
Aring Å \
Ascr 𝒜 \
Assign ≔ \
Atilde Ã \
Auml Ä \
Backslash ∖ \
Barv ⫧ \
Barwed ⌆ \
Bcy Б \
Because ∵ \
Bernoullis ℬ \
Beta Β \
Bfr 𝔅 \
Bopf 𝔹 \
Breve ˘ \
Bscr ℬ \
Bumpeq ≎ \
CHcy Ч \
COPY © \
Cacute Ć \
Cap ⋒ \
CapitalDifferentialD ⅅ \
Cayleys ℭ \
Ccaron Č \
Ccedil Ç \
Ccirc Ĉ \
Cconint ∰ \
Cdot Ċ \
Cedilla ¸ \
CenterDot · \
Cfr ℭ \
Chi Χ \
CircleDot ⊙ \
CircleMinus ⊖ \
CirclePlus ⊕ \
CircleTimes ⊗ \
ClockwiseContourIntegral ∲ \
CloseCurlyDoubleQuote ” \
CloseCurlyQuote ’ \
Colon ∷ \
Colone ⩴ \
Congruent ≡ \
Conint ∯ \
ContourIntegral ∮ \
Copf ℂ \
Coproduct ∐ \
CounterClockwiseContourIntegral ∳ \
Cross ⨯ \
Cscr 𝒞 \
Cup ⋓ \
CupCap ≍ \
DD ⅅ \
DDotrahd ⤑ \
DJcy Ђ \
DScy Ѕ \
DZcy Џ \
Dagger ‡ \
Darr ↡ \
Dashv ⫤ \
Dcaron Ď \
Dcy Д \
Del ∇ \
Delta Δ \
Dfr 𝔇 \
DiacriticalAcute ´ \
DiacriticalDot ˙ \
DiacriticalDoubleAcute ˝ \
DiacriticalGrave ` \
DiacriticalTilde ˜ \
Diamond ⋄ \
DifferentialD ⅆ \
Dopf 𝔻 \
Dot ¨ \
DotDot \u{20DC} \
DotEqual ≐ \
DoubleContourIntegral ∯ \
DoubleDot ¨ \
DoubleDownArrow ⇓ \
DoubleLeftArrow ⇐ \
DoubleLeftRightArrow ⇔ \
DoubleLeftTee ⫤ \
DoubleLongLeftArrow ⟸ \
DoubleLongLeftRightArrow ⟺ \
DoubleLongRightArrow ⟹ \
DoubleRightArrow ⇒ \
DoubleRightTee ⊨ \
DoubleUpArrow ⇑ \
DoubleUpDownArrow ⇕ \
DoubleVerticalBar ∥ \
DownArrow ↓ \
DownArrowBar ⤓ \
DownArrowUpArrow ⇵ \
DownBreve \u{0311} \
DownLeftRightVector ⥐ \
DownLeftTeeVector ⥞ \
DownLeftVector ↽ \
DownLeftVectorBar ⥖ \
DownRightTeeVector ⥟ \
DownRightVector ⇁ \
DownRightVectorBar ⥗ \
DownTee ⊤ \
DownTeeArrow ↧ \
Downarrow ⇓ \
Dscr 𝒟 \
Dstrok Đ \
ENG Ŋ \
ETH Ð \
Eacute É \
Ecaron Ě \
Ecirc Ê \
Ecy Э \
Edot Ė \
Efr 𝔈 \
Egrave È \
Element ∈ \
Emacr Ē \
EmptySmallSquare ◻ \
EmptyVerySmallSquare ▫ \
Eogon Ę \
Eopf 𝔼 \
Epsilon Ε \
Equal ⩵ \
EqualTilde ≂ \
Equilibrium ⇌ \
Escr ℰ \
Esim ⩳ \
Eta Η \
Euml Ë \
Exists ∃ \
ExponentialE ⅇ \
Fcy Ф \
Ffr 𝔉 \
FilledSmallSquare ◼ \
FilledVerySmallSquare ▪ \
Fopf 𝔽 \
ForAll ∀ \
Fouriertrf ℱ \
Fscr ℱ \
GJcy Ѓ \
GT > \
Gamma Γ \
Gammad Ϝ \
Gbreve Ğ \
Gcedil Ģ \
Gcirc Ĝ \
Gcy Г \
Gdot Ġ \
Gfr 𝔊 \
Gg ⋙ \
Gopf 𝔾 \
GreaterEqual ≥ \
GreaterEqualLess ⋛ \
GreaterFullEqual ≧ \
GreaterGreater ⪢ \
GreaterLess ≷ \
GreaterSlantEqual ⩾ \
GreaterTilde ≳ \
Gscr 𝒢 \
Gt ≫ \
HARDcy Ъ \
Hacek ˇ \
Hat ^ \
Hcirc Ĥ \
Hfr ℌ \
HilbertSpace ℋ \
Hopf ℍ \
HorizontalLine ─ \
Hscr ℋ \
Hstrok Ħ \
HumpDownHump ≎ \
HumpEqual ≏ \
IEcy Е \
IJlig Ĳ \
IOcy Ё \
Iacute Í \
Icirc Î \
Icy И \
Idot İ \
Ifr ℑ \
Igrave Ì \
Im ℑ \
Imacr Ī \
ImaginaryI ⅈ \
Implies ⇒ \
Int ∬ \
Integral ∫ \
Intersection ⋂ \
InvisibleComma \u{2063} \
InvisibleTimes \u{2062} \
Iogon Į \
Iopf 𝕀 \
Iota Ι \
Iscr ℐ \
Itilde Ĩ \
Iukcy І \
Iuml Ï \
Jcirc Ĵ \
Jcy Й \
Jfr 𝔍 \
Jopf 𝕁 \
Jscr 𝒥 \
Jsercy Ј \
Jukcy Є \
KHcy Х \
KJcy Ќ \
Kappa Κ \
Kcedil Ķ \
Kcy К \
Kfr 𝔎 \
Kopf 𝕂 \
Kscr 𝒦 \
LJcy Љ \
LT < \
Lacute Ĺ \
Lambda Λ \
Lang ⟪ \
Laplacetrf ℒ \
Larr ↞ \
Lcaron Ľ \
Lcedil Ļ \
Lcy Л \
LeftAngleBracket ⟨ \
LeftArrow ← \
LeftArrowBar ⇤ \
LeftArrowRightArrow ⇆ \
LeftCeiling ⌈ \
LeftDoubleBracket ⟦ \
LeftDownTeeVector ⥡ \
LeftDownVector ⇃ \
LeftDownVectorBar ⥙ \
LeftFloor ⌊ \
LeftRightArrow ↔ \
LeftRightVector ⥎ \
LeftTee ⊣ \
LeftTeeArrow ↤ \
LeftTeeVector ⥚ \
LeftTriangle ⊲ \
LeftTriangleBar ⧏ \
LeftTriangleEqual ⊴ \
LeftUpDownVector ⥑ \
LeftUpTeeVector ⥠ \
LeftUpVector ↿ \
LeftUpVectorBar ⥘ \
LeftVector ↼ \
LeftVectorBar ⥒ \
Leftarrow ⇐ \
Leftrightarrow ⇔ \
LessEqualGreater ⋚ \
LessFullEqual ≦ \
LessGreater ≶ \
LessLess ⪡ \
LessSlantEqual ⩽ \
LessTilde ≲ \
Lfr 𝔏 \
Ll ⋘ \
Lleftarrow ⇚ \
Lmidot Ŀ \
LongLeftArrow ⟵ \
LongLeftRightArrow ⟷ \
LongRightArrow ⟶ \
Longleftarrow ⟸ \
Longleftrightarrow ⟺ \
Longrightarrow ⟹ \
Lopf 𝕃 \
LowerLeftArrow ↙ \
LowerRightArrow ↘ \
Lscr ℒ \
Lsh ↰ \
Lstrok Ł \
Lt ≪ \
Map ⤅ \
Mcy М \
MediumSpace \u{205F} \
Mellintrf ℳ \
Mfr 𝔐 \
MinusPlus ∓ \
Mopf 𝕄 \
Mscr ℳ \
Mu Μ \
NJcy Њ \
Nacute Ń \
Ncaron Ň \
Ncedil Ņ \
Ncy Н \
NegativeMediumSpace \u{200B} \
NegativeThickSpace \u{200B} \
NegativeThinSpace \u{200B} \
NegativeVeryThinSpace \u{200B} \
NestedGreaterGreater ≫ \
NestedLessLess ≪ \
NewLine \u{000A} \
Nfr 𝔑 \
NoBreak \u{2060} \
NonBreakingSpace \u{00A0} \
Nopf ℕ \
Not ⫬ \
NotCongruent ≢ \
NotCupCap ≭ \
NotDoubleVerticalBar ∦ \
NotElement ∉ \
NotEqual ≠ \
NotEqualTilde ≂\u{0338} \
NotExists ∄ \
NotGreater ≯ \
NotGreaterEqual ≱ \
NotGreaterFullEqual ≧\u{0338} \
NotGreaterGreater ≫\u{0338} \
NotGreaterLess ≹ \
NotGreaterSlantEqual ⩾\u{0338} \
NotGreaterTilde ≵ \
NotHumpDownHump ≎\u{0338} \
NotHumpEqual ≏\u{0338} \
NotLeftTriangle ⋪ \
NotLeftTriangleBar ⧏\u{0338} \
NotLeftTriangleEqual ⋬ \
NotLess ≮ \
NotLessEqual ≰ \
NotLessGreater ≸ \
NotLessLess ≪\u{0338} \
NotLessSlantEqual ⩽\u{0338} \
NotLessTilde ≴ \
NotNestedGreaterGreater ⪢\u{0338} \
NotNestedLessLess ⪡\u{0338} \
NotPrecedes ⊀ \
NotPrecedesEqual ⪯\u{0338} \
NotPrecedesSlantEqual ⋠ \
NotReverseElement ∌ \
NotRightTriangle ⋫ \
NotRightTriangleBar ⧐\u{0338} \
NotRightTriangleEqual ⋭ \
NotSquareSubset ⊏\u{0338} \
NotSquareSubsetEqual ⋢ \
NotSquareSuperset ⊐\u{0338} \
NotSquareSupersetEqual ⋣ \
NotSubset ⊂\u{20D2} \
NotSubsetEqual ⊈ \
NotSucceeds ⊁ \
NotSucceedsEqual ⪰\u{0338} \
NotSucceedsSlantEqual ⋡ \
NotSucceedsTilde ≿\u{0338} \
NotSuperset ⊃\u{20D2} \
NotSupersetEqual ⊉ \
NotTilde ≁ \
NotTildeEqual ≄ \
NotTildeFullEqual ≇ \
NotTildeTilde ≉ \
NotVerticalBar ∤ \
Nscr 𝒩 \
Ntilde Ñ \
Nu Ν \
OElig Œ \
Oacute Ó \
Ocirc Ô \
Ocy О \
Odblac Ő \
Ofr 𝔒 \
Ograve Ò \
Omacr Ō \
Omega Ω \
Omicron Ο \
Oopf 𝕆 \
OpenCurlyDoubleQuote “ \
OpenCurlyQuote ‘ \
Or ⩔ \
Oscr 𝒪 \
Oslash Ø \
Otilde Õ \
Otimes ⨷ \
Ouml Ö \
OverBar ‾ \
OverBrace ⏞ \
OverBracket ⎴ \
OverParenthesis ⏜ \
PartialD ∂ \
Pcy П \
Pfr 𝔓 \
Phi Φ \
Pi Π \
PlusMinus ± \
Poincareplane ℌ \
Popf ℙ \
Pr ⪻ \
Precedes ≺ \
PrecedesEqual ⪯ \
PrecedesSlantEqual ≼ \
PrecedesTilde ≾ \
Prime ″ \
Product ∏ \
Proportion ∷ \
Proportional ∝ \
Pscr 𝒫 \
Psi Ψ \
QUOT \" \
Qfr 𝔔 \
Qopf ℚ \
Qscr 𝒬 \
RBarr ⤐ \
REG ® \
Racute Ŕ \
Rang ⟫ \
Rarr ↠ \
Rarrtl ⤖ \
Rcaron Ř \
Rcedil Ŗ \
Rcy Р \
Re ℜ \
ReverseElement ∋ \
ReverseEquilibrium ⇋ \
ReverseUpEquilibrium ⥯ \
Rfr ℜ \
Rho Ρ \
RightAngleBracket ⟩ \
RightArrow → \
RightArrowBar ⇥ \
RightArrowLeftArrow ⇄ \
RightCeiling ⌉ \
RightDoubleBracket ⟧ \
RightDownTeeVector ⥝ \
RightDownVector ⇂ \
RightDownVectorBar ⥕ \
RightFloor ⌋ \
RightTee ⊢ \
RightTeeArrow ↦ \
RightTeeVector ⥛ \
RightTriangle ⊳ \
RightTriangleBar ⧐ \
RightTriangleEqual ⊵ \
RightUpDownVector ⥏ \
RightUpTeeVector ⥜ \
RightUpVector ↾ \
RightUpVectorBar ⥔ \
RightVector ⇀ \
RightVectorBar ⥓ \
Rightarrow ⇒ \
Ropf ℝ \
RoundImplies ⥰ \
Rrightarrow ⇛ \
Rscr ℛ \
Rsh ↱ \
RuleDelayed ⧴ \
SHCHcy Щ \
SHcy Ш \
SOFTcy Ь \
Sacute Ś \
Sc ⪼ \
Scaron Š \
Scedil Ş \
Scirc Ŝ \
Scy С \
Sfr 𝔖 \
ShortDownArrow ↓ \
ShortLeftArrow ← \
ShortRightArrow → \
ShortUpArrow ↑ \
Sigma Σ \
SmallCircle ∘ \
Sopf 𝕊 \
Sqrt √ \
Square □ \
SquareIntersection ⊓ \
SquareSubset ⊏ \
SquareSubsetEqual ⊑ \
SquareSuperset ⊐ \
SquareSupersetEqual ⊒ \
SquareUnion ⊔ \
Sscr 𝒮 \
Star ⋆ \
Sub ⋐ \
Subset ⋐ \
SubsetEqual ⊆ \
Succeeds ≻ \
SucceedsEqual ⪰ \
SucceedsSlantEqual ≽ \
SucceedsTilde ≿ \
SuchThat ∋ \
Sum ∑ \
Sup ⋑ \
Superset ⊃ \
SupersetEqual ⊇ \
Supset ⋑ \
THORN Þ \
TRADE ™ \
TSHcy Ћ \
TScy Ц \
Tab \u{0009} \
Tau Τ \
Tcaron Ť \
Tcedil Ţ \
Tcy Т \
Tfr 𝔗 \
Therefore ∴ \
Theta Θ \
ThickSpace \u{205F}\u{200A} \
ThinSpace \u{2009} \
Tilde ∼ \
TildeEqual ≃ \
TildeFullEqual ≅ \
TildeTilde ≈ \
Topf 𝕋 \
TripleDot \u{20DB} \
Tscr 𝒯 \
Tstrok Ŧ \
Uacute Ú \
Uarr ↟ \
Uarrocir ⥉ \
Ubrcy Ў \
Ubreve Ŭ \
Ucirc Û \
Ucy У \
Udblac Ű \
Ufr 𝔘 \
Ugrave Ù \
Umacr Ū \
UnderBar _ \
UnderBrace ⏟ \
UnderBracket ⎵ \
UnderParenthesis ⏝ \
Union ⋃ \
UnionPlus ⊎ \
Uogon Ų \
Uopf 𝕌 \
UpArrow ↑ \
UpArrowBar ⤒ \
UpArrowDownArrow ⇅ \
UpDownArrow ↕ \
UpEquilibrium ⥮ \
UpTee ⊥ \
UpTeeArrow ↥ \
Uparrow ⇑ \
Updownarrow ⇕ \
UpperLeftArrow ↖ \
UpperRightArrow ↗ \
Upsi ϒ \
Upsilon Υ \
Uring Ů \
Uscr 𝒰 \
Utilde Ũ \
Uuml Ü \
VDash ⊫ \
Vbar ⫫ \
Vcy В \
Vdash ⊩ \
Vdashl ⫦ \
Vee ⋁ \
Verbar ‖ \
Vert ‖ \
VerticalBar ∣ \
VerticalLine | \
VerticalSeparator ❘ \
VerticalTilde ≀ \
VeryThinSpace \u{200A} \
Vfr 𝔙 \
Vopf 𝕍 \
Vscr 𝒱 \
Vvdash ⊪ \
Wcirc Ŵ \
Wedge ⋀ \
Wfr 𝔚 \
Wopf 𝕎 \
Wscr 𝒲 \
Xfr 𝔛 \
Xi Ξ \
Xopf 𝕏 \
Xscr 𝒳 \
YAcy Я \
YIcy Ї \
YUcy Ю \
Yacute Ý \
Ycirc Ŷ \
Ycy Ы \
Yfr 𝔜 \
Yopf 𝕐 \
Yscr 𝒴 \
Yuml Ÿ \
ZHcy Ж \
Zacute Ź \
Zcaron Ž \
Zcy З \
Zdot Ż \
ZeroWidthSpace \u{200B} \
Zeta Ζ \
Zfr ℨ \
Zopf ℤ \
Zscr 𝒵 \
aacute á \
abreve ă \
ac ∾ \
acE ∾\u{0333} \
acd ∿ \
acirc â \
acute ´ \
acy а \
aelig æ \
af \u{2061} \
afr 𝔞 \
agrave à \
alefsym ℵ \
aleph ℵ \
alpha α \
amacr ā \
amalg ⨿ \
amp & \
and ∧ \
andand ⩕ \
andd ⩜ \
andslope ⩘ \
andv ⩚ \
ang ∠ \
ange ⦤ \
angle ∠ \
angmsd ∡ \
angmsdaa ⦨ \
angmsdab ⦩ \
angmsdac ⦪ \
angmsdad ⦫ \
angmsdae ⦬ \
angmsdaf ⦭ \
angmsdag ⦮ \
angmsdah ⦯ \
angrt ∟ \
angrtvb ⊾ \
angrtvbd ⦝ \
angsph ∢ \
angst Å \
angzarr ⍼ \
aogon ą \
aopf 𝕒 \
ap ≈ \
apE ⩰ \
apacir ⩯ \
ape ≊ \
apid ≋ \
apos ' \
approx ≈ \
approxeq ≊ \
aring å \
ascr 𝒶 \
ast * \
asymp ≈ \
asympeq ≍ \
atilde ã \
auml ä \
awconint ∳ \
awint ⨑ \
bNot ⫭ \
backcong ≌ \
backepsilon ϶ \
backprime ‵ \
backsim ∽ \
backsimeq ⋍ \
barvee ⊽ \
barwed ⌅ \
barwedge ⌅ \
bbrk ⎵ \
bbrktbrk ⎶ \
bcong ≌ \
bcy б \
bdquo „ \
becaus ∵ \
because ∵ \
bemptyv ⦰ \
bepsi ϶ \
bernou ℬ \
beta β \
beth ℶ \
between ≬ \
bfr 𝔟 \
bigcap ⋂ \
bigcirc ◯ \
bigcup ⋃ \
bigodot ⨀ \
bigoplus ⨁ \
bigotimes ⨂ \
bigsqcup ⨆ \
bigstar ★ \
bigtriangledown ▽ \
bigtriangleup △ \
biguplus ⨄ \
bigvee ⋁ \
bigwedge ⋀ \
bkarow ⤍ \
blacklozenge ⧫ \
blacksquare ▪ \
blacktriangle ▴ \
blacktriangledown ▾ \
blacktriangleleft ◂ \
blacktriangleright ▸ \
blank ␣ \
blk12 ▒ \
blk14 ░ \
blk34 ▓ \
block █ \
bne =\u{20E5} \
bnequiv ≡\u{20E5} \
bnot ⌐ \
bopf 𝕓 \
bot ⊥ \
bottom ⊥ \
bowtie ⋈ \
boxDL ╗ \
boxDR ╔ \
boxDl ╖ \
boxDr ╓ \
boxH ═ \
boxHD ╦ \
boxHU ╩ \
boxHd ╤ \
boxHu ╧ \
boxUL ╝ \
boxUR ╚ \
boxUl ╜ \
boxUr ╙ \
boxV ║ \
boxVH ╬ \
boxVL ╣ \
boxVR ╠ \
boxVh ╫ \
boxVl ╢ \
boxVr ╟ \
boxbox ⧉ \
boxdL ╕ \
boxdR ╒ \
boxdl ┐ \
boxdr ┌ \
boxh ─ \
boxhD ╥ \
boxhU ╨ \
boxhd ┬ \
boxhu ┴ \
boxminus ⊟ \
boxplus ⊞ \
boxtimes ⊠ \
boxuL ╛ \
boxuR ╘ \
boxul ┘ \
boxur └ \
boxv │ \
boxvH ╪ \
boxvL ╡ \
boxvR ╞ \
boxvh ┼ \
boxvl ┤ \
boxvr ├ \
bprime ‵ \
breve ˘ \
brvbar ¦ \
bscr 𝒷 \
bsemi ⁏ \
bsim ∽ \
bsime ⋍ \
bsol \\ \
bsolb ⧅ \
bsolhsub ⟈ \
bull • \
bullet • \
bump ≎ \
bumpE ⪮ \
bumpe ≏ \
bumpeq ≏ \
cacute ć \
cap ∩ \
capand ⩄ \
capbrcup ⩉ \
capcap ⩋ \
capcup ⩇ \
capdot ⩀ \
caps ∩\u{FE00} \
caret ⁁ \
caron ˇ \
ccaps ⩍ \
ccaron č \
ccedil ç \
ccirc ĉ \
ccups ⩌ \
ccupssm ⩐ \
cdot ċ \
cedil ¸ \
cemptyv ⦲ \
cent ¢ \
centerdot · \
cfr 𝔠 \
chcy ч \
check ✓ \
checkmark ✓ \
chi χ \
cir ○ \
cirE ⧃ \
circ ˆ \
circeq ≗ \
circlearrowleft ↺ \
circlearrowright ↻ \
circledR ® \
circledS Ⓢ \
circledast ⊛ \
circledcirc ⊚ \
circleddash ⊝ \
cire ≗ \
cirfnint ⨐ \
cirmid ⫯ \
cirscir ⧂ \
clubs ♣ \
clubsuit ♣ \
colon : \
colone ≔ \
coloneq ≔ \
comma , \
commat @ \
comp ∁ \
compfn ∘ \
complement ∁ \
complexes ℂ \
cong ≅ \
congdot ⩭ \
conint ∮ \
copf 𝕔 \
coprod ∐ \
copy © \
copysr ℗ \
crarr ↵ \
cross ✗ \
cscr 𝒸 \
csub ⫏ \
csube ⫑ \
csup ⫐ \
csupe ⫒ \
ctdot ⋯ \
cudarrl ⤸ \
cudarrr ⤵ \
cuepr ⋞ \
cuesc ⋟ \
cularr ↶ \
cularrp ⤽ \
cup ∪ \
cupbrcap ⩈ \
cupcap ⩆ \
cupcup ⩊ \
cupdot ⊍ \
cupor ⩅ \
cups ∪\u{FE00} \
curarr ↷ \
curarrm ⤼ \
curlyeqprec ⋞ \
curlyeqsucc ⋟ \
curlyvee ⋎ \
curlywedge ⋏ \
curren ¤ \
curvearrowleft ↶ \
curvearrowright ↷ \
cuvee ⋎ \
cuwed ⋏ \
cwconint ∲ \
cwint ∱ \
cylcty ⌭ \
dArr ⇓ \
dHar ⥥ \
dagger † \
daleth ℸ \
darr ↓ \
dash ‐ \
dashv ⊣ \
dbkarow ⤏ \
dblac ˝ \
dcaron ď \
dcy д \
dd ⅆ \
ddagger ‡ \
ddarr ⇊ \
ddotseq ⩷ \
deg ° \
delta δ \
demptyv ⦱ \
dfisht ⥿ \
dfr 𝔡 \
dharl ⇃ \
dharr ⇂ \
diam ⋄ \
diamond ⋄ \
diamondsuit ♦ \
diams ♦ \
die ¨ \
digamma ϝ \
disin ⋲ \
div ÷ \
divide ÷ \
divideontimes ⋇ \
divonx ⋇ \
djcy ђ \
dlcorn ⌞ \
dlcrop ⌍ \
dollar $ \
dopf 𝕕 \
dot ˙ \
doteq ≐ \
doteqdot ≑ \
dotminus ∸ \
dotplus ∔ \
dotsquare ⊡ \
doublebarwedge ⌆ \
downarrow ↓ \
downdownarrows ⇊ \
downharpoonleft ⇃ \
downharpoonright ⇂ \
drbkarow ⤐ \
drcorn ⌟ \
drcrop ⌌ \
dscr 𝒹 \
dscy ѕ \
dsol ⧶ \
dstrok đ \
dtdot ⋱ \
dtri ▿ \
dtrif ▾ \
duarr ⇵ \
duhar ⥯ \
dwangle ⦦ \
dzcy џ \
dzigrarr ⟿ \
eDDot ⩷ \
eDot ≑ \
eacute é \
easter ⩮ \
ecaron ě \
ecir ≖ \
ecirc ê \
ecolon ≕ \
ecy э \
edot ė \
ee ⅇ \
efDot ≒ \
efr 𝔢 \
eg ⪚ \
egrave è \
egs ⪖ \
egsdot ⪘ \
el ⪙ \
elinters ⏧ \
ell ℓ \
els ⪕ \
elsdot ⪗ \
emacr ē \
empty ∅ \
emptyset ∅ \
emptyv ∅ \
emsp \u{2003} \
emsp13 \u{2004} \
emsp14 \u{2005} \
eng ŋ \
ensp \u{2002} \
eogon ę \
eopf 𝕖 \
epar ⋕ \
eparsl ⧣ \
eplus ⩱ \
epsi ε \
epsilon ε \
epsiv ϵ \
eqcirc ≖ \
eqcolon ≕ \
eqsim ≂ \
eqslantgtr ⪖ \
eqslantless ⪕ \
equals = \
equest ≟ \
equiv ≡ \
equivDD ⩸ \
eqvparsl ⧥ \
erDot ≓ \
erarr ⥱ \
escr ℯ \
esdot ≐ \
esim ≂ \
eta η \
eth ð \
euml ë \
euro € \
excl ! \
exist ∃ \
expectation ℰ \
exponentiale ⅇ \
fallingdotseq ≒ \
fcy ф \
female ♀ \
ffilig ﬃ \
fflig ﬀ \
ffllig ﬄ \
ffr 𝔣 \
filig ﬁ \
fjlig fj \
flat ♭ \
fllig ﬂ \
fltns ▱ \
fnof ƒ \
fopf 𝕗 \
forall ∀ \
fork ⋔ \
forkv ⫙ \
fpartint ⨍ \
frac12 ½ \
frac13 ⅓ \
frac14 ¼ \
frac15 ⅕ \
frac16 ⅙ \
frac18 ⅛ \
frac23 ⅔ \
frac25 ⅖ \
frac34 ¾ \
frac35 ⅗ \
frac38 ⅜ \
frac45 ⅘ \
frac56 ⅚ \
frac58 ⅝ \
frac78 ⅞ \
frasl ⁄ \
frown ⌢ \
fscr 𝒻 \
gE ≧ \
gEl ⪌ \
gacute ǵ \
gamma γ \
gammad ϝ \
gap ⪆ \
gbreve ğ \
gcirc ĝ \
gcy г \
gdot ġ \
ge ≥ \
gel ⋛ \
geq ≥ \
geqq ≧ \
geqslant ⩾ \
ges ⩾ \
gescc ⪩ \
gesdot ⪀ \
gesdoto ⪂ \
gesdotol ⪄ \
gesl ⋛\u{FE00} \
gesles ⪔ \
gfr 𝔤 \
gg ≫ \
ggg ⋙ \
gimel ℷ \
gjcy ѓ \
gl ≷ \
glE ⪒ \
gla ⪥ \
glj ⪤ \
gnE ≩ \
gnap ⪊ \
gnapprox ⪊ \
gne ⪈ \
gneq ⪈ \
gneqq ≩ \
gnsim ⋧ \
gopf 𝕘 \
grave ` \
gscr ℊ \
gsim ≳ \
gsime ⪎ \
gsiml ⪐ \
gt > \
gtcc ⪧ \
gtcir ⩺ \
gtdot ⋗ \
gtlPar ⦕ \
gtquest ⩼ \
gtrapprox ⪆ \
gtrarr ⥸ \
gtrdot ⋗ \
gtreqless ⋛ \
gtreqqless ⪌ \
gtrless ≷ \
gtrsim ≳ \
gvertneqq ≩\u{FE00} \
gvnE ≩\u{FE00} \
hArr ⇔ \
hairsp \u{200A} \
half ½ \
hamilt ℋ \
hardcy ъ \
harr ↔ \
harrcir ⥈ \
harrw ↭ \
hbar ℏ \
hcirc ĥ \
hearts ♥ \
heartsuit ♥ \
hellip … \
hercon ⊹ \
hfr 𝔥 \
hksearow ⤥ \
hkswarow ⤦ \
hoarr ⇿ \
homtht ∻ \
hookleftarrow ↩ \
hookrightarrow ↪ \
hopf 𝕙 \
horbar ― \
hscr 𝒽 \
hslash ℏ \
hstrok ħ \
hybull ⁃ \
hyphen ‐ \
iacute í \
ic \u{2063} \
icirc î \
icy и \
iecy е \
iexcl ¡ \
iff ⇔ \
ifr 𝔦 \
igrave ì \
ii ⅈ \
iiiint ⨌ \
iiint ∭ \
iinfin ⧜ \
iiota ℩ \
ijlig ĳ \
imacr ī \
image ℑ \
imagline ℐ \
imagpart ℑ \
imath ı \
imof ⊷ \
imped Ƶ \
in ∈ \
incare ℅ \
infin ∞ \
infintie ⧝ \
inodot ı \
int ∫ \
intcal ⊺ \
integers ℤ \
intercal ⊺ \
intlarhk ⨗ \
intprod ⨼ \
iocy ё \
iogon į \
iopf 𝕚 \
iota ι \
iprod ⨼ \
iquest ¿ \
iscr 𝒾 \
isin ∈ \
isinE ⋹ \
isindot ⋵ \
isins ⋴ \
isinsv ⋳ \
isinv ∈ \
it \u{2062} \
itilde ĩ \
iukcy і \
iuml ï \
jcirc ĵ \
jcy й \
jfr 𝔧 \
jmath ȷ \
jopf 𝕛 \
jscr 𝒿 \
jsercy ј \
jukcy є \
kappa κ \
kappav ϰ \
kcedil ķ \
kcy к \
kfr 𝔨 \
kgreen ĸ \
khcy х \
kjcy ќ \
kopf 𝕜 \
kscr 𝓀 \
lAarr ⇚ \
lArr ⇐ \
lAtail ⤛ \
lBarr ⤎ \
lE ≦ \
lEg ⪋ \
lHar ⥢ \
lacute ĺ \
laemptyv ⦴ \
lagran ℒ \
lambda λ \
lang ⟨ \
langd ⦑ \
langle ⟨ \
lap ⪅ \
laquo « \
larr ← \
larrb ⇤ \
larrbfs ⤟ \
larrfs ⤝ \
larrhk ↩ \
larrlp ↫ \
larrpl ⤹ \
larrsim ⥳ \
larrtl ↢ \
lat ⪫ \
latail ⤙ \
late ⪭ \
lates ⪭\u{FE00} \
lbarr ⤌ \
lbbrk ❲ \
lbrace { \
lbrack [ \
lbrke ⦋ \
lbrksld ⦏ \
lbrkslu ⦍ \
lcaron ľ \
lcedil ļ \
lceil ⌈ \
lcub { \
lcy л \
ldca ⤶ \
ldquo “ \
ldquor „ \
ldrdhar ⥧ \
ldrushar ⥋ \
ldsh ↲ \
le ≤ \
leftarrow ← \
leftarrowtail ↢ \
leftharpoondown ↽ \
leftharpoonup ↼ \
leftleftarrows ⇇ \
leftrightarrow ↔ \
leftrightarrows ⇆ \
leftrightharpoons ⇋ \
leftrightsquigarrow ↭ \
leftthreetimes ⋋ \
leg ⋚ \
leq ≤ \
leqq ≦ \
leqslant ⩽ \
les ⩽ \
lescc ⪨ \
lesdot ⩿ \
lesdoto ⪁ \
lesdotor ⪃ \
lesg ⋚\u{FE00} \
lesges ⪓ \
lessapprox ⪅ \
lessdot ⋖ \
lesseqgtr ⋚ \
lesseqqgtr ⪋ \
lessgtr ≶ \
lesssim ≲ \
lfisht ⥼ \
lfloor ⌊ \
lfr 𝔩 \
lg ≶ \
lgE ⪑ \
lhard ↽ \
lharu ↼ \
lharul ⥪ \
lhblk ▄ \
ljcy љ \
ll ≪ \
llarr ⇇ \
llcorner ⌞ \
llhard ⥫ \
lltri ◺ \
lmidot ŀ \
lmoust ⎰ \
lmoustache ⎰ \
lnE ≨ \
lnap ⪉ \
lnapprox ⪉ \
lne ⪇ \
lneq ⪇ \
lneqq ≨ \
lnsim ⋦ \
loang ⟬ \
loarr ⇽ \
lobrk ⟦ \
longleftarrow ⟵ \
longleftrightarrow ⟷ \
longmapsto ⟼ \
longrightarrow ⟶ \
looparrowleft ↫ \
looparrowright ↬ \
lopar ⦅ \
lopf 𝕝 \
loplus ⨭ \
lotimes ⨴ \
lowast ∗ \
lowbar _ \
loz ◊ \
lozenge ◊ \
lozf ⧫ \
lpar ( \
lparlt ⦓ \
lrarr ⇆ \
lrcorner ⌟ \
lrhar ⇋ \
lrhard ⥭ \
lrm \u{200E} \
lrtri ⊿ \
lsaquo ‹ \
lscr 𝓁 \
lsh ↰ \
lsim ≲ \
lsime ⪍ \
lsimg ⪏ \
lsqb [ \
lsquo ‘ \
lsquor ‚ \
lstrok ł \
lt < \
ltcc ⪦ \
ltcir ⩹ \
ltdot ⋖ \
lthree ⋋ \
ltimes ⋉ \
ltlarr ⥶ \
ltquest ⩻ \
ltrPar ⦖ \
ltri ◃ \
ltrie ⊴ \
ltrif ◂ \
lurdshar ⥊ \
luruhar ⥦ \
lvertneqq ≨\u{FE00} \
lvnE ≨\u{FE00} \
mDDot ∺ \
macr ¯ \
male ♂ \
malt ✠ \
maltese ✠ \
map ↦ \
mapsto ↦ \
mapstodown ↧ \
mapstoleft ↤ \
mapstoup ↥ \
marker ▮ \
mcomma ⨩ \
mcy м \
mdash — \
measuredangle ∡ \
mfr 𝔪 \
mho ℧ \
micro µ \
mid ∣ \
midast * \
midcir ⫰ \
middot · \
minus − \
minusb ⊟ \
minusd ∸ \
minusdu ⨪ \
mlcp ⫛ \
mldr … \
mnplus ∓ \
models ⊧ \
mopf 𝕞 \
mp ∓ \
mscr 𝓂 \
mstpos ∾ \
mu μ \
multimap ⊸ \
mumap ⊸ \
nGg ⋙\u{0338} \
nGt ≫\u{20D2} \
nGtv ≫\u{0338} \
nLeftarrow ⇍ \
nLeftrightarrow ⇎ \
nLl ⋘\u{0338} \
nLt ≪\u{20D2} \
nLtv ≪\u{0338} \
nRightarrow ⇏ \
nVDash ⊯ \
nVdash ⊮ \
nabla ∇ \
nacute ń \
nang ∠\u{20D2} \
nap ≉ \
napE ⩰\u{0338} \
napid ≋\u{0338} \
napos ŉ \
napprox ≉ \
natur ♮ \
natural ♮ \
naturals ℕ \
nbsp \u{00A0} \
nbump ≎\u{0338} \
nbumpe ≏\u{0338} \
ncap ⩃ \
ncaron ň \
ncedil ņ \
ncong ≇ \
ncongdot ⩭\u{0338} \
ncup ⩂ \
ncy н \
ndash – \
ne ≠ \
neArr ⇗ \
nearhk ⤤ \
nearr ↗ \
nearrow ↗ \
nedot ≐\u{0338} \
nequiv ≢ \
nesear ⤨ \
nesim ≂\u{0338} \
nexist ∄ \
nexists ∄ \
nfr 𝔫 \
ngE ≧\u{0338} \
nge ≱ \
ngeq ≱ \
ngeqq ≧\u{0338} \
ngeqslant ⩾\u{0338} \
nges ⩾\u{0338} \
ngsim ≵ \
ngt ≯ \
ngtr ≯ \
nhArr ⇎ \
nharr ↮ \
nhpar ⫲ \
ni ∋ \
nis ⋼ \
nisd ⋺ \
niv ∋ \
njcy њ \
nlArr ⇍ \
nlE ≦\u{0338} \
nlarr ↚ \
nldr ‥ \
nle ≰ \
nleftarrow ↚ \
nleftrightarrow ↮ \
nleq ≰ \
nleqq ≦\u{0338} \
nleqslant ⩽\u{0338} \
nles ⩽\u{0338} \
nless ≮ \
nlsim ≴ \
nlt ≮ \
nltri ⋪ \
nltrie ⋬ \
nmid ∤ \
nopf 𝕟 \
not ¬ \
notin ∉ \
notinE ⋹\u{0338} \
notindot ⋵\u{0338} \
notinva ∉ \
notinvb ⋷ \
notinvc ⋶ \
notni ∌ \
notniva ∌ \
notnivb ⋾ \
notnivc ⋽ \
npar ∦ \
nparallel ∦ \
nparsl ⫽\u{20E5} \
npart ∂\u{0338} \
npolint ⨔ \
npr ⊀ \
nprcue ⋠ \
npre ⪯\u{0338} \
nprec ⊀ \
npreceq ⪯\u{0338} \
nrArr ⇏ \
nrarr ↛ \
nrarrc ⤳\u{0338} \
nrarrw ↝\u{0338} \
nrightarrow ↛ \
nrtri ⋫ \
nrtrie ⋭ \
nsc ⊁ \
nsccue ⋡ \
nsce ⪰\u{0338} \
nscr 𝓃 \
nshortmid ∤ \
nshortparallel ∦ \
nsim ≁ \
nsime ≄ \
nsimeq ≄ \
nsmid ∤ \
nspar ∦ \
nsqsube ⋢ \
nsqsupe ⋣ \
nsub ⊄ \
nsubE ⫅\u{0338} \
nsube ⊈ \
nsubset ⊂\u{20D2} \
nsubseteq ⊈ \
nsubseteqq ⫅\u{0338} \
nsucc ⊁ \
nsucceq ⪰\u{0338} \
nsup ⊅ \
nsupE ⫆\u{0338} \
nsupe ⊉ \
nsupset ⊃\u{20D2} \
nsupseteq ⊉ \
nsupseteqq ⫆\u{0338} \
ntgl ≹ \
ntilde ñ \
ntlg ≸ \
ntriangleleft ⋪ \
ntrianglelefteq ⋬ \
ntriangleright ⋫ \
ntrianglerighteq ⋭ \
nu ν \
num # \
numero № \
numsp \u{2007} \
nvDash ⊭ \
nvHarr ⤄ \
nvap ≍\u{20D2} \
nvdash ⊬ \
nvge ≥\u{20D2} \
nvgt >\u{20D2} \
nvinfin ⧞ \
nvlArr ⤂ \
nvle ≤\u{20D2} \
nvlt <\u{20D2} \
nvltrie ⊴\u{20D2} \
nvrArr ⤃ \
nvrtrie ⊵\u{20D2} \
nvsim ∼\u{20D2} \
nwArr ⇖ \
nwarhk ⤣ \
nwarr ↖ \
nwarrow ↖ \
nwnear ⤧ \
oS Ⓢ \
oacute ó \
oast ⊛ \
ocir ⊚ \
ocirc ô \
ocy о \
odash ⊝ \
odblac ő \
odiv ⨸ \
odot ⊙ \
odsold ⦼ \
oelig œ \
ofcir ⦿ \
ofr 𝔬 \
ogon ˛ \
ograve ò \
ogt ⧁ \
ohbar ⦵ \
ohm Ω \
oint ∮ \
olarr ↺ \
olcir ⦾ \
olcross ⦻ \
oline ‾ \
olt ⧀ \
omacr ō \
omega ω \
omicron ο \
omid ⦶ \
ominus ⊖ \
oopf 𝕠 \
opar ⦷ \
operp ⦹ \
oplus ⊕ \
or ∨ \
orarr ↻ \
ord ⩝ \
order ℴ \
orderof ℴ \
ordf ª \
ordm º \
origof ⊶ \
oror ⩖ \
orslope ⩗ \
orv ⩛ \
oscr ℴ \
oslash ø \
osol ⊘ \
otilde õ \
otimes ⊗ \
otimesas ⨶ \
ouml ö \
ovbar ⌽ \
par ∥ \
para ¶ \
parallel ∥ \
parsim ⫳ \
parsl ⫽ \
part ∂ \
pcy п \
percnt % \
period . \
permil ‰ \
perp ⊥ \
pertenk ‱ \
pfr 𝔭 \
phi φ \
phiv ϕ \
phmmat ℳ \
phone ☎ \
pi π \
pitchfork ⋔ \
piv ϖ \
planck ℏ \
planckh ℎ \
plankv ℏ \
plus + \
plusacir ⨣ \
plusb ⊞ \
pluscir ⨢ \
plusdo ∔ \
plusdu ⨥ \
pluse ⩲ \
plusmn ± \
plussim ⨦ \
plustwo ⨧ \
pm ± \
pointint ⨕ \
popf 𝕡 \
pound £ \
pr ≺ \
prE ⪳ \
prap ⪷ \
prcue ≼ \
pre ⪯ \
prec ≺ \
precapprox ⪷ \
preccurlyeq ≼ \
preceq ⪯ \
precnapprox ⪹ \
precneqq ⪵ \
precnsim ⋨ \
precsim ≾ \
prime ′ \
primes ℙ \
prnE ⪵ \
prnap ⪹ \
prnsim ⋨ \
prod ∏ \
profalar ⌮ \
profline ⌒ \
profsurf ⌓ \
prop ∝ \
propto ∝ \
prsim ≾ \
prurel ⊰ \
pscr 𝓅 \
psi ψ \
puncsp \u{2008} \
qfr 𝔮 \
qint ⨌ \
qopf 𝕢 \
qprime ⁗ \
qscr 𝓆 \
quaternions ℍ \
quatint ⨖ \
quest ? \
questeq ≟ \
quot \" \
rAarr ⇛ \
rArr ⇒ \
rAtail ⤜ \
rBarr ⤏ \
rHar ⥤ \
race ∽\u{0331} \
racute ŕ \
radic √ \
raemptyv ⦳ \
rang ⟩ \
rangd ⦒ \
range ⦥ \
rangle ⟩ \
raquo » \
rarr → \
rarrap ⥵ \
rarrb ⇥ \
rarrbfs ⤠ \
rarrc ⤳ \
rarrfs ⤞ \
rarrhk ↪ \
rarrlp ↬ \
rarrpl ⥅ \
rarrsim ⥴ \
rarrtl ↣ \
rarrw ↝ \
ratail ⤚ \
ratio ∶ \
rationals ℚ \
rbarr ⤍ \
rbbrk ❳ \
rbrace } \
rbrack ] \
rbrke ⦌ \
rbrksld ⦎ \
rbrkslu ⦐ \
rcaron ř \
rcedil ŗ \
rceil ⌉ \
rcub } \
rcy р \
rdca ⤷ \
rdldhar ⥩ \
rdquo ” \
rdquor ” \
rdsh ↳ \
real ℜ \
realine ℛ \
realpart ℜ \
reals ℝ \
rect ▭ \
reg ® \
rfisht ⥽ \
rfloor ⌋ \
rfr 𝔯 \
rhard ⇁ \
rharu ⇀ \
rharul ⥬ \
rho ρ \
rhov ϱ \
rightarrow → \
rightarrowtail ↣ \
rightharpoondown ⇁ \
rightharpoonup ⇀ \
rightleftarrows ⇄ \
rightleftharpoons ⇌ \
rightrightarrows ⇉ \
rightsquigarrow ↝ \
rightthreetimes ⋌ \
ring ˚ \
risingdotseq ≓ \
rlarr ⇄ \
rlhar ⇌ \
rlm \u{200F} \
rmoust ⎱ \
rmoustache ⎱ \
rnmid ⫮ \
roang ⟭ \
roarr ⇾ \
robrk ⟧ \
ropar ⦆ \
ropf 𝕣 \
roplus ⨮ \
rotimes ⨵ \
rpar ) \
rpargt ⦔ \
rppolint ⨒ \
rrarr ⇉ \
rsaquo › \
rscr 𝓇 \
rsh ↱ \
rsqb ] \
rsquo ’ \
rsquor ’ \
rthree ⋌ \
rtimes ⋊ \
rtri ▹ \
rtrie ⊵ \
rtrif ▸ \
rtriltri ⧎ \
ruluhar ⥨ \
rx ℞ \
sacute ś \
sbquo ‚ \
sc ≻ \
scE ⪴ \
scap ⪸ \
scaron š \
sccue ≽ \
sce ⪰ \
scedil ş \
scirc ŝ \
scnE ⪶ \
scnap ⪺ \
scnsim ⋩ \
scpolint ⨓ \
scsim ≿ \
scy с \
sdot ⋅ \
sdotb ⊡ \
sdote ⩦ \
seArr ⇘ \
searhk ⤥ \
searr ↘ \
searrow ↘ \
sect § \
semi ; \
seswar ⤩ \
setminus ∖ \
setmn ∖ \
sext ✶ \
sfr 𝔰 \
sfrown ⌢ \
sharp ♯ \
shchcy щ \
shcy ш \
shortmid ∣ \
shortparallel ∥ \
shy \u{00AD} \
sigma σ \
sigmaf ς \
sigmav ς \
sim ∼ \
simdot ⩪ \
sime ≃ \
simeq ≃ \
simg ⪞ \
simgE ⪠ \
siml ⪝ \
simlE ⪟ \
simne ≆ \
simplus ⨤ \
simrarr ⥲ \
slarr ← \
smallsetminus ∖ \
smashp ⨳ \
smeparsl ⧤ \
smid ∣ \
smile ⌣ \
smt ⪪ \
smte ⪬ \
smtes ⪬\u{FE00} \
softcy ь \
sol / \
solb ⧄ \
solbar ⌿ \
sopf 𝕤 \
spades ♠ \
spadesuit ♠ \
spar ∥ \
sqcap ⊓ \
sqcaps ⊓\u{FE00} \
sqcup ⊔ \
sqcups ⊔\u{FE00} \
sqsub ⊏ \
sqsube ⊑ \
sqsubset ⊏ \
sqsubseteq ⊑ \
sqsup ⊐ \
sqsupe ⊒ \
sqsupset ⊐ \
sqsupseteq ⊒ \
squ □ \
square □ \
squarf ▪ \
squf ▪ \
srarr → \
sscr 𝓈 \
ssetmn ∖ \
ssmile ⌣ \
sstarf ⋆ \
star ☆ \
starf ★ \
straightepsilon ϵ \
straightphi ϕ \
strns ¯ \
sub ⊂ \
subE ⫅ \
subdot ⪽ \
sube ⊆ \
subedot ⫃ \
submult ⫁ \
subnE ⫋ \
subne ⊊ \
subplus ⪿ \
subrarr ⥹ \
subset ⊂ \
subseteq ⊆ \
subseteqq ⫅ \
subsetneq ⊊ \
subsetneqq ⫋ \
subsim ⫇ \
subsub ⫕ \
subsup ⫓ \
succ ≻ \
succapprox ⪸ \
succcurlyeq ≽ \
succeq ⪰ \
succnapprox ⪺ \
succneqq ⪶ \
succnsim ⋩ \
succsim ≿ \
sum ∑ \
sung ♪ \
sup ⊃ \
sup1 ¹ \
sup2 ² \
sup3 ³ \
supE ⫆ \
supdot ⪾ \
supdsub ⫘ \
supe ⊇ \
supedot ⫄ \
suphsol ⟉ \
suphsub ⫗ \
suplarr ⥻ \
supmult ⫂ \
supnE ⫌ \
supne ⊋ \
supplus ⫀ \
supset ⊃ \
supseteq ⊇ \
supseteqq ⫆ \
supsetneq ⊋ \
supsetneqq ⫌ \
supsim ⫈ \
supsub ⫔ \
supsup ⫖ \
swArr ⇙ \
swarhk ⤦ \
swarr ↙ \
swarrow ↙ \
swnwar ⤪ \
szlig ß \
target ⌖ \
tau τ \
tbrk ⎴ \
tcaron ť \
tcedil ţ \
tcy т \
tdot \u{20DB} \
telrec ⌕ \
tfr 𝔱 \
there4 ∴ \
therefore ∴ \
theta θ \
thetasym ϑ \
thetav ϑ \
thickapprox ≈ \
thicksim ∼ \
thinsp \u{2009} \
thkap ≈ \
thksim ∼ \
thorn þ \
tilde ˜ \
times × \
timesb ⊠ \
timesbar ⨱ \
timesd ⨰ \
tint ∭ \
toea ⤨ \
top ⊤ \
topbot ⌶ \
topcir ⫱ \
topf 𝕥 \
topfork ⫚ \
tosa ⤩ \
tprime ‴ \
trade ™ \
triangle ▵ \
triangledown ▿ \
triangleleft ◃ \
trianglelefteq ⊴ \
triangleq ≜ \
triangleright ▹ \
trianglerighteq ⊵ \
tridot ◬ \
trie ≜ \
triminus ⨺ \
triplus ⨹ \
trisb ⧍ \
tritime ⨻ \
trpezium ⏢ \
tscr 𝓉 \
tscy ц \
tshcy ћ \
tstrok ŧ \
twixt ≬ \
twoheadleftarrow ↞ \
twoheadrightarrow ↠ \
uArr ⇑ \
uHar ⥣ \
uacute ú \
uarr ↑ \
ubrcy ў \
ubreve ŭ \
ucirc û \
ucy у \
udarr ⇅ \
udblac ű \
udhar ⥮ \
ufisht ⥾ \
ufr 𝔲 \
ugrave ù \
uharl ↿ \
uharr ↾ \
uhblk ▀ \
ulcorn ⌜ \
ulcorner ⌜ \
ulcrop ⌏ \
ultri ◸ \
umacr ū \
uml ¨ \
uogon ų \
uopf 𝕦 \
uparrow ↑ \
updownarrow ↕ \
upharpoonleft ↿ \
upharpoonright ↾ \
uplus ⊎ \
upsi υ \
upsih ϒ \
upsilon υ \
upuparrows ⇈ \
urcorn ⌝ \
urcorner ⌝ \
urcrop ⌎ \
uring ů \
urtri ◹ \
uscr 𝓊 \
utdot ⋰ \
utilde ũ \
utri ▵ \
utrif ▴ \
uuarr ⇈ \
uuml ü \
uwangle ⦧ \
vArr ⇕ \
vBar ⫨ \
vBarv ⫩ \
vDash ⊨ \
vangrt ⦜ \
varepsilon ϵ \
varkappa ϰ \
varnothing ∅ \
varphi ϕ \
varpi ϖ \
varpropto ∝ \
varr ↕ \
varrho ϱ \
varsigma ς \
varsubsetneq ⊊\u{FE00} \
varsubsetneqq ⫋\u{FE00} \
varsupsetneq ⊋\u{FE00} \
varsupsetneqq ⫌\u{FE00} \
vartheta ϑ \
vartriangleleft ⊲ \
vartriangleright ⊳ \
vcy в \
vdash ⊢ \
vee ∨ \
veebar ⊻ \
veeeq ≚ \
vellip ⋮ \
verbar | \
vert | \
vfr 𝔳 \
vltri ⊲ \
vnsub ⊂\u{20D2} \
vnsup ⊃\u{20D2} \
vopf 𝕧 \
vprop ∝ \
vrtri ⊳ \
vscr 𝓋 \
vsubnE ⫋\u{FE00} \
vsubne ⊊\u{FE00} \
vsupnE ⫌\u{FE00} \
vsupne ⊋\u{FE00} \
vzigzag ⦚ \
wcirc ŵ \
wedbar ⩟ \
wedge ∧ \
wedgeq ≙ \
weierp ℘ \
wfr 𝔴 \
wopf 𝕨 \
wp ℘ \
wr ≀ \
wreath ≀ \
wscr 𝓌 \
xcap ⋂ \
xcirc ◯ \
xcup ⋃ \
xdtri ▽ \
xfr 𝔵 \
xhArr ⟺ \
xharr ⟷ \
xi ξ \
xlArr ⟸ \
xlarr ⟵ \
xmap ⟼ \
xnis ⋻ \
xodot ⨀ \
xopf 𝕩 \
xoplus ⨁ \
xotime ⨂ \
xrArr ⟹ \
xrarr ⟶ \
xscr 𝓍 \
xsqcup ⨆ \
xuplus ⨄ \
xutri △ \
xvee ⋁ \
xwedge ⋀ \
yacute ý \
yacy я \
ycirc ŷ \
ycy ы \
yen ¥ \
yfr 𝔶 \
yicy ї \
yopf 𝕪 \
yscr 𝓎 \
yucy ю \
yuml ÿ \
zacute ź \
zcaron ž \
zcy з \
zdot ż \
zeetrf ℨ \
zeta ζ \
zfr 𝔷 \
zhcy ж \
zigrarr ⇝ \
zopf 𝕫 \
zscr 𝓏 \
zwj \u{200D} \
zwnj \u{200C}";

/// `namedCharacterReferences`: `parseNamedCharRefData namedCharRefData`, sorted by name.
static NAMED_CHARACTER_REFERENCES: crate::sync::OnceLock<Vec<(&'static str, &'static str)>> =
    crate::sync::OnceLock::new();

/// `parseNamedCharRefData data`: name, space, denotation, space, … (no name or denotation holds a
/// space).
fn parse_named_char_ref_data(data: &'static str) -> Vec<(&'static str, &'static str)> {
    let mut acc = Vec::with_capacity(2125);
    let mut rest = data;
    while !rest.is_empty() {
        let (name, after) = rest.split_once(' ').unwrap_or((rest, ""));
        let (denotation, after) = after.split_once(' ').unwrap_or((after, ""));
        acc.push((name, denotation));
        rest = after;
    }
    acc
}
fn named(r: &str) -> Option<LString> {
    let refs =
        NAMED_CHARACTER_REFERENCES.get_or_init(|| parse_named_char_ref_data(NAMED_CHAR_REF_DATA));
    // `Array.binSearch` by name; the names are distinct.
    refs.binary_search_by(|(n, _)| (*n).cmp(r))
        .ok()
        .map(|i| LString::new(refs[i].1))
}
/// `namedCharacterReference? ref`.
#[lean_obj::lean_export("Lean.Html.namedCharacterReference?")]
pub fn named_character_reference_q(r: LString) -> LOption<LString> {
    LOption::from_option(named(r.as_str()))
}
/// `numericCharacterReference?.digit?`'s value of the decimal or hexadecimal digit `c`.
fn digit(c: char) -> Option<u32> {
    match c {
        '0'..='9' => Some(c as u32 - '0' as u32),
        'a'..='f' => Some(10 + c as u32 - 'a' as u32),
        'A'..='F' => Some(10 + c as u32 - 'A' as u32),
        _ => None,
    }
}
/// `numericCharacterReference?.digit? c` (private, src/Lean/Data/Html/CharRef.lean).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.CharRef.0.Lean.Html.numericCharacterReference?.digit?",
    boxed
)]
fn numeric_character_reference_q_digit_q(c: char) -> LOption<lean_obj::Nat> {
    LOption::from_option(digit(c).map(|d| lean_obj::Nat::small(d as usize)))
}
/// `numericCharacterReference?.numeric radix ref i`: the number that the digits of `ref` (bytes
/// `b`) from byte `i` on denote in base `radix`, capped at 0x110000 (one past the largest code
/// point); `none` when there are no digits or one is not a digit of the base. Characters are read
/// as `String.Pos.Raw.get'` and `next'` read them.
fn numeric(radix: u64, b: &[u8], mut i: usize) -> Option<u64> {
    use slean_rt::string as rt;
    if i >= b.len() {
        return None;
    }
    let mut n: u64 = 0;
    while i < b.len() {
        let c = rt::decode_at(b, i).map_or(rt::CHAR_DEFAULT, |(c, _)| c);
        let d = u64::from(digit(char::from_u32(c)?)?);
        if d >= radix {
            return None;
        }
        n = n.saturating_mul(radix).saturating_add(d).min(0x110000);
        i += rt::utf8_width(b[i]);
    }
    Some(n)
}
/// `numericCharacterReference?.numeric radix ref i` (private, src/Lean/Data/Html/CharRef.lean).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.CharRef.0.Lean.Html.numericCharacterReference?.numeric",
    boxed
)]
fn numeric_character_reference_q_numeric(
    radix: &lean_obj::Nat,
    r: &LString,
    i: lean_types::init::prelude::PosRaw,
) -> LOption<lean_obj::Nat> {
    let radix = radix.to_u64().unwrap_or(u64::MAX);
    let i = i.byte_idx().to_small().unwrap_or(usize::MAX);
    LOption::from_option(numeric(radix, r.as_bytes(), i).map(lean_obj::Nat::from_u64))
}
/// `numericCharacterReference? ref`'s number: `#` and decimal digits, or `#x` or `#X` and
/// hexadecimal digits.
fn numeric_ref(b: &[u8]) -> Option<u64> {
    if b.first() != Some(&b'#') {
        return None;
    }
    match b.get(1)? {
        b'x' | b'X' => numeric(16, b, 2),
        _ => numeric(10, b, 1),
    }
}
/// `numericCharacterReference? ref`: the number that the body `ref` of a numeric character
/// reference `&ref;` denotes, in decimal (`&#123;`) or hexadecimal (`&#x7B;`) notation, not
/// checked to be a Unicode scalar value (a number above U+10FFFF is 0x110000); `none` when `ref`
/// is not `#` or `#x` followed by one or more digits.
#[lean_obj::lean_export("Lean.Html.numericCharacterReference?", boxed)]
pub fn numeric_character_reference_q(r: &LString) -> LOption<lean_obj::Nat> {
    LOption::from_option(numeric_ref(r.as_bytes()).map(lean_obj::Nat::from_u64))
}
/// `characterReference?.scalar? n`: the character `n` denotes, as a string, unless `n` is above
/// U+10FFFF or the character is U+0000, U+000D, a noncharacter, or a control other than ASCII
/// whitespace.
fn scalar(n: u64) -> Option<LString> {
    if n > 0x10FFFF {
        return None;
    }
    // `Char.ofNat n`: a surrogate is `'\0'`.
    let c = char::from_u32(n as u32).map_or(0, |c| c as u32);
    if c == 0
        || c == 0x0D
        || is_non_character_u(c)
        || (is_control_u(c) && !is_ascii_whitespace_u(c))
    {
        return None;
    }
    char::from_u32(c).map(|c| LString::new(c.encode_utf8(&mut [0; 4])))
}
/// `characterReference?.scalar? n` (private, src/Lean/Data/Html/CharRef.lean).
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.CharRef.0.Lean.Html.characterReference?.scalar?",
    boxed
)]
fn character_reference_q_scalar_q(n: &lean_obj::Nat) -> LOption<LString> {
    LOption::from_option(n.to_u64().and_then(scalar))
}
/// `characterReference? ref`: a numeric reference's character (`scalar?`), else a named one's.
#[lean_obj::lean_export("Lean.Html.characterReference?")]
pub fn character_reference_q(r: LString) -> LOption<LString> {
    LOption::from_option(match numeric_ref(r.as_bytes()) {
        Some(n) => scalar(n),
        None => named(r.as_str()),
    })
}

// ----- Lean/Data/Html/Spec.lean: void elements -----

/// `voidElements`, sorted.
const VOID_ELEMENTS: [&str; 14] = [
    "area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source",
    "track", "wbr",
];
/// `isVoidElement tagName`: case-insensitively (`String.toLower`, ASCII letters).
#[lean_obj::lean_export("Lean.Html.isVoidElement", boxed)]
pub fn is_void_element(tag: LString) -> bool {
    void_element(tag.as_str())
}
fn void_element(tag: &str) -> bool {
    VOID_ELEMENTS
        .binary_search(&tag.to_ascii_lowercase().as_str())
        .is_ok()
}

// ----- Lean/Data/Html/Basic.lean -----

use lean_obj::LArray;
use lean_types::lean::data::html::basic::{Html, HtmlApi, HtmlView};

/// `Html.empty`.
#[lean_obj::lean_export("Lean.Html.empty", module = "Lean.Data.Html.Basic")]
pub fn empty() -> Html {
    Html::seq(LArray::from_vec(Vec::new()))
}
fn is_empty_u(h: &Html) -> bool {
    match h.view() {
        HtmlView::Seq { a0 } => a0.iter().all(is_empty_u),
        HtmlView::Text { a0 } | HtmlView::Raw { a0 } => a0.as_str().is_empty(),
        _ => false,
    }
}
/// `Html.isEmpty h`.
#[lean_obj::lean_export("Lean.Html.isEmpty", boxed)]
pub fn is_empty(h: &Html) -> bool {
    is_empty_u(h)
}
/// `Html.ofString escape s`.
#[lean_obj::lean_export("Lean.Html.ofString", boxed)]
pub fn of_string(escape: bool, s: LString) -> Html {
    if escape { Html::text(s) } else { Html::raw(s) }
}
fn seq(v: Vec<Html>) -> Html {
    Html::seq(LArray::from_vec(v))
}
/// `Html.append x y`: empty sequences dropped, sequences merged.
#[lean_obj::lean_export("Lean.Html.append")]
pub fn append(x: Html, y: Html) -> Html {
    match (x.view(), y.view()) {
        (HtmlView::Seq { a0: xs }, HtmlView::Seq { a0: ys }) => {
            if is_empty_u(&x) {
                Html::seq(ys.clone())
            } else if is_empty_u(&y) {
                Html::seq(xs.clone())
            } else {
                seq(xs.iter().chain(ys.iter()).cloned().collect())
            }
        }
        (HtmlView::Seq { a0: xs }, _) => {
            if xs.is_empty() {
                y
            } else {
                seq(xs
                    .iter()
                    .cloned()
                    .chain(std::iter::once(y.clone()))
                    .collect())
            }
        }
        (_, HtmlView::Seq { a0: ys }) => {
            if ys.is_empty() {
                x
            } else {
                seq(std::iter::once(x.clone())
                    .chain(ys.iter().cloned())
                    .collect())
            }
        }
        _ => seq(vec![x, y]),
    }
}
/// `Html.ofArray hs`: appended one by one from `empty`.
#[lean_obj::lean_export("Lean.Html.ofArray", boxed)]
pub fn of_array(hs: &LArray<Html>) -> Html {
    hs.iter().fold(empty(), |acc, h| append(acc, h.clone()))
}
/// `Html.ofList hs`.
#[lean_obj::lean_export("Lean.Html.ofList", boxed)]
pub fn of_list(hs: &lean_types::List<Html>) -> Html {
    hs.iter().fold(empty(), |acc, h| append(acc, h.clone()))
}
/// `Html.ofOption h?`.
#[lean_obj::lean_export("Lean.Html.ofOption", boxed)]
pub fn of_option(h: &LOption<Html>) -> Html {
    h.get().cloned().unwrap_or_else(empty)
}

// ----- Lean/Data/Html/Printer.lean -----

fn escape_attr_val(v: &str) -> String {
    v.replace('&', "&amp;").replace('"', "&quot;")
}
fn escape_text(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}
/// `RenderWorkItemKind`: what an entry of [`RenderWorkItemStack`] stands for.
#[derive(Clone, Copy)]
enum RenderWorkItemKind {
    Html,
    Attr,
    EndAttrs,
    EndElement,
    EndVoidElement,
}

/// `RenderWorkItemStack`: `render.go`'s pending work (its kinds, and the forests and strings
/// they use).
struct RenderWorkItemStack {
    kinds: Vec<RenderWorkItemKind>,
    htmls: Vec<Html>,
    strs: Vec<LString>,
}

impl RenderWorkItemStack {
    /// `RenderWorkItemStack.pushKind q kind`.
    fn push_kind(mut self, kind: RenderWorkItemKind) -> Self {
        self.kinds.push(kind);
        self
    }

    /// `RenderWorkItemStack.pushHtml q value`.
    fn push_html(mut self, value: Html) -> Self {
        self.htmls.push(value);
        self
    }

    /// `RenderWorkItemStack.pushStr q str`.
    fn push_str(mut self, str: LString) -> Self {
        self.strs.push(str);
        self
    }

    /// `RenderWorkItemStack.popKind q h` (`h : q.kinds.size ≠ 0`).
    fn pop_kind(mut self) -> (RenderWorkItemKind, Self) {
        let kind = self.kinds.pop().expect("popKind: a kind (h)");
        (kind, self)
    }

    /// `RenderWorkItemStack.popHtml! q` (`render` pushes a forest with each `.html` kind).
    fn pop_html_bang(mut self) -> (Html, Self) {
        let value = self
            .htmls
            .pop()
            .expect("popHtml!: a forest for each .html kind");
        (value, self)
    }

    /// `RenderWorkItemStack.popStr! q` (`render` pushes the strings each kind pops).
    fn pop_str_bang(mut self) -> (LString, Self) {
        let str = self.strs.pop().expect("popStr!: the strings of each kind");
        (str, self)
    }
}

/// `Html.render h`: HTML5 syntax, attribute values double-quoted, empty values minimized.
#[lean_obj::lean_export("Lean.Html.render")]
pub fn render(h: Html) -> LString {
    use RenderWorkItemKind as K;
    let q = RenderWorkItemStack {
        kinds: vec![K::Html],
        htmls: vec![h],
        strs: Vec::new(),
    };
    LString::new(&render_go(String::new(), q))
}

/// `Html.render.go acc q`: the work items in stack order (a loop, as Lean's tail calls).
fn render_go(mut acc: String, mut q: RenderWorkItemStack) -> String {
    use RenderWorkItemKind as K;
    while !q.kinds.is_empty() {
        let (kind, q1) = q.pop_kind();
        q = q1;
        match kind {
            K::Html => {
                let (h, q1) = q.pop_html_bang();
                q = q1;
                match h.view() {
                    HtmlView::Element {
                        tag,
                        attrs,
                        children,
                    } => {
                        q = if is_empty_u(children) {
                            if void_element(tag.as_str()) {
                                q.push_kind(K::EndVoidElement)
                            } else {
                                q.push_kind(K::EndElement)
                                    .push_str(tag.clone())
                                    .push_kind(K::EndAttrs)
                            }
                        } else {
                            q.push_kind(K::EndElement)
                                .push_str(tag.clone())
                                .push_kind(K::Html)
                                .push_html(children.clone())
                                .push_kind(K::EndAttrs)
                        };
                        // `attrs.foldr (init := q) fun (k, v) q => …`: the first attribute on top.
                        for a in attrs.iter().collect::<Vec<_>>().into_iter().rev() {
                            q = q
                                .push_kind(K::Attr)
                                .push_str(a.snd().clone())
                                .push_str(a.fst().clone());
                        }
                        acc.push('<');
                        acc.push_str(tag.as_str());
                    }
                    HtmlView::Text { a0 } => acc.push_str(&escape_text(a0.as_str())),
                    HtmlView::Raw { a0 } => acc.push_str(a0.as_str()),
                    HtmlView::Seq { a0 } => {
                        for h in a0.iter().collect::<Vec<_>>().into_iter().rev() {
                            q = q.push_kind(K::Html).push_html(h.clone());
                        }
                    }
                    _ => unreachable!(),
                }
            }
            K::Attr => {
                let (k, q1) = q.pop_str_bang();
                let (v, q2) = q1.pop_str_bang();
                q = q2;
                acc.push(' ');
                acc.push_str(k.as_str());
                if !v.as_str().is_empty() {
                    acc.push_str("=\"");
                    acc.push_str(&escape_attr_val(v.as_str()));
                    acc.push('"');
                }
            }
            K::EndAttrs => acc.push('>'),
            K::EndElement => {
                let (tag, q1) = q.pop_str_bang();
                q = q1;
                acc.push_str("</");
                acc.push_str(tag.as_str());
                acc.push('>');
            }
            K::EndVoidElement => acc.push_str("/>"),
        }
    }
    acc
}

// Lean/Data/Html/Basic.lean: `rewritePost` and the `Quote Html` instance's `q`.

fn html_name(c: &str) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::NameApi as _;
    let n = lean_types::init::prelude::Name::str(
        lean_types::init::prelude::Name::anonymous(),
        LString::new("Lean"),
    );
    let n = lean_types::init::prelude::Name::str(n, LString::new("Html"));
    lean_types::init::prelude::Name::str(n, LString::new(c))
}

fn name2(a: &str, b: &str) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::NameApi as _;
    let n = lean_types::init::prelude::Name::str(
        lean_types::init::prelude::Name::anonymous(),
        LString::new(a),
    );
    lean_types::init::prelude::Name::str(n, LString::new(b))
}

fn c_app(
    f: lean_types::init::prelude::Name,
    args: Vec<lean_types::init::prelude::TSyntax>,
) -> lean_types::init::prelude::TSyntax {
    slean_init::core_data::init::meta::defs::syntax_mk_c_app(
        f,
        lean_obj::Value::into_obj(LArray::from_vec(args)),
    )
}

fn str_lit(s: &LString) -> lean_types::init::prelude::TSyntax {
    use lean_types::init::prelude::SourceInfoApi as _;
    slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
        s.clone(),
        lean_types::init::prelude::SourceInfo::none(),
    )
}

/// `quoteList` (Init/Meta/Defs.lean) with the elements quoted by `q`.
fn quote_list<T>(
    xs: &[T],
    q: &dyn Fn(&T) -> lean_types::init::prelude::TSyntax,
) -> lean_types::init::prelude::TSyntax {
    match xs.split_first() {
        None => slean_init::core_data::init::meta::defs::mk_c_ident(name2("List", "nil")),
        Some((x, rest)) => c_app(name2("List", "cons"), vec![q(x), quote_list(rest, q)]),
    }
}

/// `quoteArray` (Init/Meta/Defs.lean): `Array.mkArrayN` applied to the elements up to 8 of them,
/// else `List.toArray` of the quoted list.
fn quote_array<T: lean_obj::Value>(
    xs: &LArray<T>,
    q: &dyn Fn(&T) -> lean_types::init::prelude::TSyntax,
) -> lean_types::init::prelude::TSyntax {
    let items: Vec<T> = xs.iter().cloned().collect();
    if items.len() <= 8 {
        let args = items.iter().map(q).collect();
        c_app(name2("Array", &format!("mkArray{}", items.len())), args)
    } else {
        c_app(name2("List", "toArray"), vec![quote_list(&items, q)])
    }
}

/// `Lean.Html.instQuoteMkStr1.q h`: the term building `h`.
#[lean_obj::lean_export("Lean.Html.instQuoteMkStr1.q")]
pub fn quote_html(h: Html) -> lean_types::init::prelude::TSyntax {
    match h.view() {
        HtmlView::Element {
            tag,
            attrs,
            children,
        } => {
            let quote_attr = |a: &lean_types::Prod<LString, LString>| {
                use lean_types::ProdApi as _;
                c_app(
                    name2("Prod", "mk"),
                    vec![str_lit(a.fst()), str_lit(a.snd())],
                )
            };
            c_app(
                html_name("element"),
                vec![
                    str_lit(tag),
                    quote_array(attrs, &quote_attr),
                    quote_html(children.clone()),
                ],
            )
        }
        HtmlView::Text { a0 } => c_app(html_name("text"), vec![str_lit(a0)]),
        HtmlView::Raw { a0 } => c_app(html_name("raw"), vec![str_lit(a0)]),
        HtmlView::Seq { a0 } => c_app(
            html_name("seq"),
            vec![quote_array(a0, &|h: &Html| quote_html(h.clone()))],
        ),
        _ => unreachable!("Html: four constructors"),
    }
}

/// `Lean.Html.rewritePost fn h`: `fn` applied to every node, children first (`rewritePostM` in
/// `Id`).
#[lean_obj::lean_export("Lean.Html.rewritePost")]
pub fn rewrite_post(f: lean_obj::Obj, h: Html) -> Html {
    let f = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(f);
    fn go(f: &lean_obj::closure::Closure, h: Html) -> Html {
        let h = match h.view() {
            HtmlView::Element {
                tag,
                attrs,
                children,
            } => Html::element(tag.clone(), attrs.clone(), go(f, children.clone())),
            HtmlView::Seq { a0 } => Html::seq(LArray::from_vec(
                a0.iter().map(|c| go(f, c.clone())).collect(),
            )),
            _ => h,
        };
        Html::from_obj(f.apply1(h.into_obj()))
    }
    go(&f, h)
}

// `ofCollection`, `rewritePostM` and the explicit JSON instances' functions.

/// `Lean.Html.ofCollection hs`: `hs`'s elements appended in order, through its `ForIn Id`
/// instance (`for h in hs do out := out ++ h`, from `empty`).
#[lean_obj::lean_export("Lean.Html.ofCollection", erased = [0], red_arg(x1, x2))]
pub fn of_collection(
    inst: lean_types::init::core::ForIn<lean_obj::Obj, lean_obj::Obj>,
    hs: lean_obj::Obj,
) -> Html {
    use lean_obj::Value as _;
    static STEP: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
        lean_obj::closure::Closure::from_fn(2, |mut a| {
            let out = Html::from_obj(a.pop().expect("the accumulator"));
            let h = Html::from_obj(a.pop().expect("the element"));
            lean_types::init::core::ForInStep::<Html>::r#yield(append(out, h)).into_obj()
        })
        .into_obj()
    });
    // `ForIn` has one field (`forIn {β} x b f`); in `Id`, its result is the value.
    Html::from_obj(
        lean_obj::closure::Closure::from_obj(inst.into_obj()).apply4(
            lean_obj::Obj::boxed(0),
            hs,
            empty().into_obj(),
            STEP.get().clone(),
        ),
    )
}

/// `Lean.Html.rewritePostM fn h` (monad-generic, over the caller's `Monad` dictionary): `fn` on
/// every node in post-order, elements and sequences receiving their rewritten children.
#[lean_obj::lean_export("Lean.Html.rewritePostM", erased = [0], red_arg(x1, x2, x3))]
pub fn rewrite_post_m(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
    f: lean_obj::Obj,
    h: Html,
) -> lean_obj::Obj {
    rewrite_post_m_go(&crate::data::monad::Dict::new(&inst), &f, h)
}

/// `rewritePostM fn h` at node `h`; the continuations' Lean values are their captures (the
/// instance, `fn` and the node's parts; spec 003 FR13).
fn rewrite_post_m_go(d: &crate::data::monad::Dict, f: &lean_obj::Obj, h: Html) -> lean_obj::Obj {
    use crate::data::monad::Dict;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value as _};
    match h.view() {
        HtmlView::Element {
            tag,
            attrs,
            children,
        } => {
            let caps = vec![f.clone(), tag.clone().into_obj(), attrs.clone().into_obj()];
            d.bind_with(
                rewrite_post_m_go(d, f, children.clone()),
                caps,
                |c, children| {
                    let e = Html::element(
                        lean_obj::Value::from_obj(c[1].clone()),
                        lean_obj::Value::from_obj(c[2].clone()),
                        Html::from_obj(children),
                    );
                    Closure::cast_ref(&c[0]).apply1(e.into_obj())
                },
            )
        }
        HtmlView::Seq { a0 } => {
            // `s.mapM (rewritePostM fn)`: left to right.
            fn go(d: &Dict, f: &Obj, items: LArray<Html>, i: usize, acc: LArray<Html>) -> Obj {
                let Some(item) = items.get(i).cloned() else {
                    return Closure::cast_ref(f).apply1(Html::seq(acc).into_obj());
                };
                let caps = vec![d.inst(), f.clone(), items.into_obj(), acc.into_obj()];
                d.bind_with(rewrite_post_m_go(d, f, item), caps, move |c, h2| {
                    let acc = LArray::<Html>::from_obj(c[3].clone()).push(Html::from_obj(h2));
                    go(
                        &Dict::of(&c[0]),
                        &c[1],
                        LArray::from_obj(c[2].clone()),
                        i + 1,
                        acc,
                    )
                })
            }
            go(d, f, a0.clone(), 0, LArray::new())
        }
        _ => Closure::cast_ref(f).apply1(h.into_obj()),
    }
}

/// `Lean.Html.instToJson.to`: the compact JSON encoding (strings for text, `{r}` raw, `{t, a, c}`
/// elements with `[k, v]` attributes, arrays for sequences).
#[lean_obj::lean_export("Lean.Html.instToJson.to")]
pub fn to_json_to(h: Html) -> lean_types::lean::data::json::basic::Json {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    use lean_types::{List, Prod};
    let pair = |k: &str, v: Json| Prod::<LString, Json>::new(LString::new(k), v);
    match h.view() {
        HtmlView::Text { a0 } => Json::str(a0.clone()),
        HtmlView::Raw { a0 } => {
            crate::data::data::json::mk_obj(&List::from_vec(vec![pair("r", Json::str(a0.clone()))]))
        }
        HtmlView::Element {
            tag,
            attrs,
            children,
        } => {
            let attrs: Vec<Json> = attrs
                .iter()
                .map(|kv| {
                    Json::arr(LArray::from_vec(vec![
                        Json::str(kv.fst().clone()),
                        Json::str(kv.snd().clone()),
                    ]))
                })
                .collect();
            crate::data::data::json::mk_obj(&List::from_vec(vec![
                pair("t", Json::str(tag.clone())),
                pair("a", Json::arr(LArray::from_vec(attrs))),
                pair("c", to_json_to(children.clone())),
            ]))
        }
        HtmlView::Seq { a0 } => Json::arr(LArray::from_vec(
            a0.iter().map(|h| to_json_to(h.clone())).collect(),
        )),
        _ => unreachable!(),
    }
}

/// `Lean.Html.instFromJson.from?`: the inverse of `to`, with the instance's error messages.
#[lean_obj::lean_export("Lean.Html.instFromJson.from?")]
pub fn from_json_from_q(
    j: lean_types::lean::data::json::basic::Json,
) -> lean_types::init::prelude::Except<LString, Html> {
    use lean_types::init::prelude::Except;
    match from_json_go(&j) {
        Ok(h) => Except::ok(h),
        Err(e) => Except::error(e),
    }
}

fn from_json_go(j: &lean_types::lean::data::json::basic::Json) -> Result<Html, LString> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::data::json::basic::{Json, JsonView};
    let compress = |j: &Json| {
        crate::data::data::json::compress(j.clone())
            .as_str()
            .to_string()
    };
    let err = |s: String| LString::new(&s);
    // `o[k]?` on the object's map, as presence: `getObjVal?` answers it.
    let field = |k: &str| match crate::data::data::json::get_obj_val_q(j.clone(), &LString::new(k))
        .view()
    {
        ExceptView::Ok { a0 } => Some(a0.clone()),
        _ => None,
    };
    match j.view() {
        JsonView::Str { s } => Ok(Html::text(s.clone())),
        JsonView::Arr { elems } => {
            let mut hs = Vec::with_capacity(elems.len());
            for e in elems.iter() {
                hs.push(from_json_go(e)?);
            }
            Ok(Html::seq(LArray::from_vec(hs)))
        }
        JsonView::Obj { .. } => {
            if let Some(tag) = field("t") {
                let tag = match tag.view() {
                    JsonView::Str { s } => s.clone(),
                    _ => return Err(err(format!("Expected a string, got: {}", compress(&tag)))),
                };
                let inst = crate::data::data::json_from_to::inst_from_json_array(lean_obj::retype(
                    crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON
                        .get()
                        .clone(),
                ));
                let attrs = match crate::data::data::json_from_to::get_obj_val_as_q(
                    j.clone(),
                    lean_obj::Value::from_obj(inst.into_obj()),
                    &LString::new("a"),
                )
                .view()
                {
                    ExceptView::Ok { a0 } => LArray::<Json>::from_obj(a0.clone()),
                    ExceptView::Error { a0 } => return Err(a0.clone()),
                    _ => unreachable!(),
                };
                let mut kvs = Vec::with_capacity(attrs.len());
                for kv in attrs.iter() {
                    let pair = match kv.view() {
                        JsonView::Arr { elems } if elems.len() == 2 => {
                            match (
                                elems.get(0).map(|e| e.view()),
                                elems.get(1).map(|e| e.view()),
                            ) {
                                (Some(JsonView::Str { s: k }), Some(JsonView::Str { s: v })) => {
                                    Some((k.clone(), v.clone()))
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    match pair {
                        Some((k, v)) => kvs.push(lean_types::Prod::<LString, LString>::new(k, v)),
                        None => {
                            return Err(err(format!(
                                "Expected an array of two strings, got: {}",
                                compress(kv)
                            )));
                        }
                    }
                }
                let c = match crate::data::data::json::get_obj_val_q(j.clone(), &LString::new("c"))
                    .view()
                {
                    ExceptView::Ok { a0 } => a0.clone(),
                    ExceptView::Error { a0 } => return Err(a0.clone()),
                    _ => unreachable!(),
                };
                let children = from_json_go(&c)?;
                Ok(Html::element(tag, LArray::from_vec(kvs), children))
            } else if let Some(r) = field("r") {
                match r.view() {
                    JsonView::Str { s } => Ok(Html::raw(s.clone())),
                    _ => Err(err(format!("Expected a string, got: {}", compress(&r)))),
                }
            } else {
                Err(err(format!(
                    "Expected key \"t\" or key \"r\" in: {}",
                    compress(j)
                )))
            }
        }
        _ => Err(err(format!(
            "Expected a string, an object, or an array, got: {}",
            compress(j)
        ))),
    }
}

// Lean.Data.Html.Basic's instances (from runtime, Dec 10): the constants as compiled code builds
// them, paps of the ported functions' C entries, and the two lambdas in Rust.

lean_obj::import! {
    pap fn html_append_pap() -> lean_obj::closure::Closure = "l_Lean_Html_append" / 2;
    pap fn html_of_array_pap() -> lean_obj::closure::Closure = "l_Lean_Html_ofArray___boxed" / 1;
    pap fn html_of_list_pap() -> lean_obj::closure::Closure = "l_Lean_Html_ofList___boxed" / 1;
    pap fn html_of_option_pap() -> lean_obj::closure::Closure = "l_Lean_Html_ofOption___boxed" / 1;
    pap fn html_to_json_to_pap() -> lean_obj::closure::Closure = "l_Lean_Html_instToJson_to" / 1;
    pap fn html_quote_q_pap() -> lean_obj::closure::Closure = "l_Lean_Html_instQuoteMkStr1_q" / 1;
}

/// `instance : Coe String Html := ⟨.text⟩`.
#[lean_obj::lean_export("Lean.Html.instCoeString", module = "Lean.Data.Html.Basic")]
pub fn inst_coe_string() -> lean_obj::Obj {
    use lean_obj::Value as _;
    crate::data::data::lsp::closure_fn(1, |mut a| {
        Html::text(LString::from_obj(a.pop().expect("the string"))).into_obj()
    })
    .into_obj()
}

/// `instance : Append Html := ⟨.append⟩`.
#[lean_obj::lean_export("Lean.Html.instAppend", module = "Lean.Data.Html.Basic")]
pub fn inst_append() -> lean_obj::Obj {
    use lean_obj::Value as _;
    html_append_pap().into_obj()
}

/// `instance : Coe (Array Html) Html := ⟨ofArray⟩`.
#[lean_obj::lean_export("Lean.Html.instCoeArray", module = "Lean.Data.Html.Basic")]
pub fn inst_coe_array() -> lean_obj::Obj {
    use lean_obj::Value as _;
    html_of_array_pap().into_obj()
}

/// `instance : Coe (List Html) Html := ⟨ofList⟩`.
#[lean_obj::lean_export("Lean.Html.instCoeList", module = "Lean.Data.Html.Basic")]
pub fn inst_coe_list() -> lean_obj::Obj {
    use lean_obj::Value as _;
    html_of_list_pap().into_obj()
}

/// `instance : Coe (Option Html) Html := ⟨ofOption⟩`.
#[lean_obj::lean_export("Lean.Html.instCoeOption", module = "Lean.Data.Html.Basic")]
pub fn inst_coe_option() -> lean_obj::Obj {
    use lean_obj::Value as _;
    html_of_option_pap().into_obj()
}

/// `instance : ToJson Html where toJson := to`.
#[lean_obj::lean_export("Lean.Html.instToJson", module = "Lean.Data.Html.Basic")]
pub fn inst_to_json() -> lean_obj::Obj {
    use lean_obj::Value as _;
    html_to_json_to_pap().into_obj()
}

/// `instance : FromJson Html`: `from? j`, its error prefixed with `Failed to deserialize HTML
/// from JSON {j.compress}: `.
#[lean_obj::lean_export("Lean.Html.instFromJson", module = "Lean.Data.Html.Basic")]
pub fn inst_from_json() -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Except, ExceptApi as _, ExceptView};
    crate::data::data::lsp::closure_fn(1, |mut a| {
        let j = lean_types::lean::data::json::basic::Json::from_obj(a.pop().expect("the JSON"));
        let r = from_json_from_q(j.clone());
        let msg = match r.view() {
            ExceptView::Error { a0 } => a0.clone(),
            _ => return r.into_obj(),
        };
        let compressed = crate::data::data::json::compress(j);
        let s = format!(
            "Failed to deserialize HTML from JSON {}: {}",
            compressed.as_str(),
            msg.as_str()
        );
        Except::<LString, Html>::error(LString::new(&s)).into_obj()
    })
    .into_obj()
}

/// `instance : Quote Html `term where quote := q`.
#[lean_obj::lean_export("Lean.Html.instQuoteMkStr1", module = "Lean.Data.Html.Basic")]
pub fn inst_quote_mk_str1() -> lean_obj::Obj {
    use lean_obj::Value as _;
    html_quote_q_pap().into_obj()
}

/// `namedCharacterReferences : Array (String × String)` (private, src/Lean/Data/Html/CharRef.lean):
/// `parseNamedCharRefData namedCharRefData`, the global itself.
#[lean_obj::lean_export(
    "_private.Lean.Data.Html.CharRef.0.Lean.Html.namedCharacterReferences",
    module = "Lean.Data.Html.CharRef"
)]
pub fn named_character_references() -> lean_obj::LArray<lean_types::Prod<LString, LString>> {
    let refs =
        NAMED_CHARACTER_REFERENCES.get_or_init(|| parse_named_char_ref_data(NAMED_CHAR_REF_DATA));
    lean_obj::LArray::from_vec(
        refs.iter()
            .map(|(n, d)| {
                <lean_types::Prod<LString, LString> as lean_types::ProdApi<LString, LString>>::new(
                    LString::new(n),
                    LString::new(d),
                )
            })
            .collect(),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        pap fn p_l_lean_insttoexprhtml_toexpr_0() -> lean_obj::closure::Closure = "l_Lean_instToExprHtml_toExpr" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.CharRef.0.Lean.Html.namedCharRefData", module = "Lean.Data.Html.CharRef")] pub c_l_private_lean_data_html_charref_0_lean_html_namedcharrefdata "_private.Lean.Data.Html.CharRef.0.Lean.Html.namedCharRefData" = { s(super::NAMED_CHAR_REF_DATA) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instimpl_closed_2_00_x40_lean_data_html_basic_2686543190_hygctx_hyg_148 "Lean.instImpl._closed_2._@.Lean.Data.Html.Basic.2686543190._hygCtx._hyg.148" = {
        let x_1 = s("Html");
        let x_2 = s("Lean");
        f_l_lean_name_mkstr2(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToExprHtml", module = "Lean.Data.Html.Basic")] pub c_l_lean_insttoexprhtml "Lean.instToExprHtml" = {
        let v773_x_1 = boxed(0);
        let v773_x_2 = c_l_lean_instimpl_closed_2_00_x40_lean_data_html_basic_2686543190_hygctx_hyg_148();
        let v772_x_1 = f_l_lean_expr_const_override(v773_x_2.clone(), v773_x_1.clone());
        let v772_x_2 = obj(p_l_lean_insttoexprhtml_toexpr_0());
        ctor(0, [v772_x_2.clone(), v772_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instTypeNameHtml", module = "Lean.Data.Html.Basic")] pub c_l_lean_insttypenamehtml "Lean.instTypeNameHtml" = { c_l_lean_instimpl_closed_2_00_x40_lean_data_html_basic_2686543190_hygctx_hyg_148() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instImpl._@.Lean.Data.Html.Basic.2686543190._hygCtx._hyg.148", module = "Lean.Data.Html.Basic")] pub c_lean_instimpl_lean_data_html_basic_2686543190_hygctx_hyg_148 "Lean.instImpl._@.Lean.Data.Html.Basic.2686543190._hygCtx._hyg.148" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Html")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements", module = "Lean.Data.Html.Spec")] pub c_l_private_lean_data_html_spec_0_lean_html_voidelements "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements" = {
        let x_1 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_14();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_0 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_0" = {
        let x_1 = s("area");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_1 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_1" = {
        let x_1 = s("base");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_10 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_10" = {
        let x_1 = s("param");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_11 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_11" = {
        let x_1 = s("source");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_12 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_12" = {
        let x_1 = s("track");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_13 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_13" = {
        let x_1 = s("wbr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_14 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_14" = {
        let x_1 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_13();
        let x_2 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_12();
        let x_3 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_11();
        let x_4 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_10();
        let x_5 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_9();
        let x_6 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_8();
        let x_7 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_7();
        let x_8 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_6();
        let x_9 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_5();
        let x_10 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_4();
        let x_11 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_3();
        let x_12 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_2();
        let x_13 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_1();
        let x_14 = c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_0();
        let x_16 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let x_17 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_16.clone()).push(x_14.clone()));
        let x_18 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_17.clone()).push(x_13.clone()));
        let x_19 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_18.clone()).push(x_12.clone()));
        let x_20 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_19.clone()).push(x_11.clone()));
        let x_21 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_20.clone()).push(x_10.clone()));
        let x_22 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_21.clone()).push(x_9.clone()));
        let x_23 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_22.clone()).push(x_8.clone()));
        let x_24 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_23.clone()).push(x_7.clone()));
        let x_25 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_24.clone()).push(x_6.clone()));
        let x_26 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_25.clone()).push(x_5.clone()));
        let x_27 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_26.clone()).push(x_4.clone()));
        let x_28 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_27.clone()).push(x_3.clone()));
        let x_29 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_28.clone()).push(x_2.clone()));
        let x_30 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_29.clone()).push(x_1.clone()));
        x_30
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_2 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_2" = {
        let x_1 = s("br");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_3 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_3" = {
        let x_1 = s("col");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_4 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_4" = {
        let x_1 = s("embed");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_5 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_5" = {
        let x_1 = s("hr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_6 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_6" = {
        let x_1 = s("img");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_7 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_7" = {
        let x_1 = s("input");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_8 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_8" = {
        let x_1 = s("link");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_data_html_spec_0_lean_html_voidelements_closed_9 "_private.Lean.Data.Html.Spec.0.Lean.Html.voidElements._closed_9" = {
        let x_1 = s("meta");
        x_1
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "html/derived.rs"]
pub mod derived;
pub mod widget;
