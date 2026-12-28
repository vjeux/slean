//! Lean/Data/Markdown/Unicode/CharacterClasses.lean (Lean v4.37.0, Apache 2.0).
//!
//! CommonMark's character classes for the emphasis rules: Unicode whitespace (the `Zs` category
//! plus tab, line feed, form feed and carriage return) and Unicode punctuation (the `P` and `S`
//! categories), both per Unicode 18.0.0. The private `punctuation_<lo>_<hi>` functions form Lean's
//! binary search tree over the 381 ranges of characters above U+007F in `P` and `S`, in
//! increasing order: a leaf tests its ranges, an inner node picks a side by the first code point
//! of its right subtree.

/// `punctuation_00A1_02DF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_00A1_02DF",
    boxed
)]
pub fn punctuation_00a1_02df(v: u32) -> bool {
    matches!(v,
        // Latin-1 Supplement
        0x00A1..=0x00A9
        | 0x00AB..=0x00AC
        | 0x00AE..=0x00B1
        | 0x00B4
        | 0x00B6..=0x00B8
        | 0x00BB
        | 0x00BF
        | 0x00D7
        | 0x00F7
        // Spacing Modifier Letters
        | 0x02C2..=0x02C5
        | 0x02D2..=0x02DF
    )
}

/// `punctuation_02E5_058F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_02E5_058F",
    boxed
)]
pub fn punctuation_02e5_058f(v: u32) -> bool {
    matches!(v,
        // Spacing Modifier Letters
        0x02E5..=0x02EB
        | 0x02ED
        | 0x02EF..=0x02FF
        // Greek and Coptic
        | 0x0375
        | 0x037E
        | 0x0384..=0x0385
        | 0x0387
        | 0x03F6
        // Cyrillic
        | 0x0482
        // Armenian
        | 0x055A..=0x055F
        | 0x0589..=0x058A
        | 0x058D..=0x058F
    )
}

/// `punctuation_00A1_058F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_00A1_058F",
    boxed
)]
pub fn punctuation_00a1_058f(v: u32) -> bool {
    if v < 0x02E5 {
        punctuation_00a1_02df(v)
    } else {
        punctuation_02e5_058f(v)
    }
}

/// `punctuation_05BE_06E9 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_05BE_06E9",
    boxed
)]
pub fn punctuation_05be_06e9(v: u32) -> bool {
    matches!(v,
        // Hebrew
        0x05BE
        | 0x05C0
        | 0x05C3
        | 0x05C6
        | 0x05F3..=0x05F4
        // Arabic
        | 0x0606..=0x060F
        | 0x061B
        | 0x061D..=0x061F
        | 0x066A..=0x066D
        | 0x06D4
        | 0x06DE
        | 0x06E9
    )
}

/// `punctuation_06FD_09FD v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_06FD_09FD",
    boxed
)]
pub fn punctuation_06fd_09fd(v: u32) -> bool {
    matches!(v,
        // Arabic
        0x06FD..=0x06FE
        // Syriac
        | 0x0700..=0x070D
        // NKo
        | 0x07F6..=0x07F9
        | 0x07FE..=0x07FF
        // Samaritan
        | 0x0830..=0x083E
        // Mandaic
        | 0x085E
        // Arabic Extended-B
        | 0x0888
        // Devanagari
        | 0x0964..=0x0965
        | 0x0970
        // Bengali
        | 0x09F2..=0x09F3
        | 0x09FA..=0x09FB
        | 0x09FD
    )
}

/// `punctuation_05BE_09FD v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_05BE_09FD",
    boxed
)]
pub fn punctuation_05be_09fd(v: u32) -> bool {
    if v < 0x06FD {
        punctuation_05be_06e9(v)
    } else {
        punctuation_06fd_09fd(v)
    }
}

/// `punctuation_00A1_09FD v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_00A1_09FD",
    boxed
)]
pub fn punctuation_00a1_09fd(v: u32) -> bool {
    if v < 0x05BE {
        punctuation_00a1_058f(v)
    } else {
        punctuation_05be_09fd(v)
    }
}

/// `punctuation_0A76_0E4F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_0A76_0E4F",
    boxed
)]
pub fn punctuation_0a76_0e4f(v: u32) -> bool {
    matches!(v,
        // Gurmukhi
        0x0A76
        // Gujarati
        | 0x0AF0..=0x0AF1
        // Oriya
        | 0x0B70
        // Tamil
        | 0x0BF3..=0x0BFA
        // Telugu
        | 0x0C77
        | 0x0C7F
        // Kannada
        | 0x0C84
        // Malayalam
        | 0x0D4F
        | 0x0D79
        // Sinhala
        | 0x0DF4
        // Thai
        | 0x0E3F
        | 0x0E4F
    )
}

/// `punctuation_0E5A_104F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_0E5A_104F",
    boxed
)]
pub fn punctuation_0e5a_104f(v: u32) -> bool {
    matches!(v,
        // Thai
        0x0E5A..=0x0E5B
        // Tibetan
        | 0x0F01..=0x0F17
        | 0x0F1A..=0x0F1F
        | 0x0F34
        | 0x0F36
        | 0x0F38
        | 0x0F3A..=0x0F3D
        | 0x0F85
        | 0x0FBE..=0x0FC5
        | 0x0FC7..=0x0FCC
        | 0x0FCE..=0x0FDA
        // Myanmar
        | 0x104A..=0x104F
    )
}

/// `punctuation_0A76_104F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_0A76_104F",
    boxed
)]
pub fn punctuation_0a76_104f(v: u32) -> bool {
    if v < 0x0E5A {
        punctuation_0a76_0e4f(v)
    } else {
        punctuation_0e5a_104f(v)
    }
}

/// `punctuation_109E_180A v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_109E_180A",
    boxed
)]
pub fn punctuation_109e_180a(v: u32) -> bool {
    matches!(v,
        // Myanmar
        0x109E..=0x109F
        // Georgian
        | 0x10FB
        // Ethiopic
        | 0x1360..=0x1368
        // Ethiopic Supplement
        | 0x1390..=0x1399
        // Unified Canadian Aboriginal Syllabics
        | 0x1400
        | 0x166D..=0x166E
        // Ogham
        | 0x169B..=0x169C
        // Runic
        | 0x16EB..=0x16ED
        // Hanunoo
        | 0x1735..=0x1736
        // Khmer
        | 0x17D4..=0x17D6
        | 0x17D8..=0x17DB
        // Mongolian
        | 0x1800..=0x180A
    )
}

/// `punctuation_1940_1C3F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1940_1C3F",
    boxed
)]
pub fn punctuation_1940_1c3f(v: u32) -> bool {
    matches!(v,
        // Limbu
        0x1940
        | 0x1944..=0x1945
        // New Tai Lue
        | 0x19DE..=0x19DF
        // Khmer Symbols
        | 0x19E0..=0x19FF
        // Buginese
        | 0x1A1E..=0x1A1F
        // Tai Tham
        | 0x1AA0..=0x1AA6
        | 0x1AA8..=0x1AAD
        // Balinese
        | 0x1B4E..=0x1B4F
        | 0x1B5A..=0x1B6A
        | 0x1B74..=0x1B7F
        // Batak
        | 0x1BFC..=0x1BFF
        // Lepcha
        | 0x1C3B..=0x1C3F
    )
}

/// `punctuation_109E_1C3F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_109E_1C3F",
    boxed
)]
pub fn punctuation_109e_1c3f(v: u32) -> bool {
    if v < 0x1940 {
        punctuation_109e_180a(v)
    } else {
        punctuation_1940_1c3f(v)
    }
}

/// `punctuation_0A76_1C3F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_0A76_1C3F",
    boxed
)]
pub fn punctuation_0a76_1c3f(v: u32) -> bool {
    if v < 0x109E {
        punctuation_0a76_104f(v)
    } else {
        punctuation_109e_1c3f(v)
    }
}

/// `punctuation_00A1_1C3F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_00A1_1C3F",
    boxed
)]
pub fn punctuation_00a1_1c3f(v: u32) -> bool {
    if v < 0x0A76 {
        punctuation_00a1_09fd(v)
    } else {
        punctuation_0a76_1c3f(v)
    }
}

/// `punctuation_1C7E_205E v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1C7E_205E",
    boxed
)]
pub fn punctuation_1c7e_205e(v: u32) -> bool {
    matches!(v,
        // Ol Chiki
        0x1C7E..=0x1C7F
        // Sundanese Supplement
        | 0x1CC0..=0x1CC7
        // Vedic Extensions
        | 0x1CD3
        // Greek Extended
        | 0x1FBD
        | 0x1FBF..=0x1FC1
        | 0x1FCD..=0x1FCF
        | 0x1FDD..=0x1FDF
        | 0x1FED..=0x1FEF
        | 0x1FFD..=0x1FFE
        // General Punctuation
        | 0x2010..=0x2027
        | 0x2030..=0x205E
    )
}

/// `punctuation_207A_2129 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_207A_2129",
    boxed
)]
pub fn punctuation_207a_2129(v: u32) -> bool {
    matches!(v,
        // Superscripts and Subscripts
        0x207A..=0x207E
        | 0x208A..=0x208E
        // Currency Symbols
        | 0x20A0..=0x20C4
        // Letterlike Symbols
        | 0x2100..=0x2101
        | 0x2103..=0x2106
        | 0x2108..=0x2109
        | 0x2114
        | 0x2116..=0x2118
        | 0x211E..=0x2123
        | 0x2125
        | 0x2127
        | 0x2129
    )
}

/// `punctuation_1C7E_2129 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1C7E_2129",
    boxed
)]
pub fn punctuation_1c7e_2129(v: u32) -> bool {
    if v < 0x207A {
        punctuation_1c7e_205e(v)
    } else {
        punctuation_207a_2129(v)
    }
}

/// `punctuation_212E_24E9 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_212E_24E9",
    boxed
)]
pub fn punctuation_212e_24e9(v: u32) -> bool {
    matches!(v,
        // Letterlike Symbols
        0x212E
        | 0x213A..=0x213B
        | 0x2140..=0x2144
        | 0x214A..=0x214D
        | 0x214F
        // Number Forms
        | 0x218A..=0x218B
        // Arrows
        | 0x2190..=0x21FF
        // Mathematical Operators
        | 0x2200..=0x22FF
        // Miscellaneous Technical
        | 0x2300..=0x23FF
        // Control Pictures
        | 0x2400..=0x2429
        // Optical Character Recognition
        | 0x2440..=0x244A
        // Enclosed Alphanumerics
        | 0x249C..=0x24E9
    )
}

/// `punctuation_2500_2AFF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_2500_2AFF",
    boxed
)]
pub fn punctuation_2500_2aff(v: u32) -> bool {
    matches!(v,
        // Box Drawing
        0x2500..=0x257F
        // Block Elements
        | 0x2580..=0x259F
        // Geometric Shapes
        | 0x25A0..=0x25FF
        // Miscellaneous Symbols
        | 0x2600..=0x26FF
        // Dingbats
        | 0x2700..=0x2775
        | 0x2794..=0x27BF
        // Miscellaneous Mathematical Symbols-A
        | 0x27C0..=0x27EF
        // Supplemental Arrows-A
        | 0x27F0..=0x27FF
        // Braille Patterns
        | 0x2800..=0x28FF
        // Supplemental Arrows-B
        | 0x2900..=0x297F
        // Miscellaneous Mathematical Symbols-B
        | 0x2980..=0x29FF
        // Supplemental Mathematical Operators
        | 0x2A00..=0x2AFF
    )
}

/// `punctuation_212E_2AFF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_212E_2AFF",
    boxed
)]
pub fn punctuation_212e_2aff(v: u32) -> bool {
    if v < 0x2500 {
        punctuation_212e_24e9(v)
    } else {
        punctuation_2500_2aff(v)
    }
}

/// `punctuation_1C7E_2AFF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1C7E_2AFF",
    boxed
)]
pub fn punctuation_1c7e_2aff(v: u32) -> bool {
    if v < 0x212E {
        punctuation_1c7e_2129(v)
    } else {
        punctuation_212e_2aff(v)
    }
}

/// `punctuation_2B00_2FD5 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_2B00_2FD5",
    boxed
)]
pub fn punctuation_2b00_2fd5(v: u32) -> bool {
    matches!(v,
        // Miscellaneous Symbols and Arrows
        0x2B00..=0x2B73
        | 0x2B76..=0x2BFF
        // Coptic
        | 0x2CE5..=0x2CEA
        | 0x2CF9..=0x2CFC
        | 0x2CFE..=0x2CFF
        // Tifinagh
        | 0x2D70
        // Supplemental Punctuation
        | 0x2E00..=0x2E2E
        | 0x2E30..=0x2E5D
        | 0x2E60..=0x2E63
        // CJK Radicals Supplement
        | 0x2E80..=0x2E99
        | 0x2E9B..=0x2EF3
        // Kangxi Radicals
        | 0x2F00..=0x2FD5
    )
}

/// `punctuation_2FF0_31E5 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_2FF0_31E5",
    boxed
)]
pub fn punctuation_2ff0_31e5(v: u32) -> bool {
    matches!(v,
        // Ideographic Description Characters
        0x2FF0..=0x2FFF
        // CJK Symbols and Punctuation
        | 0x3001..=0x3004
        | 0x3008..=0x3020
        | 0x3030
        | 0x3036..=0x3037
        | 0x303D..=0x303F
        // Hiragana
        | 0x309B..=0x309C
        // Katakana
        | 0x30A0
        | 0x30FB
        // Kanbun
        | 0x3190..=0x3191
        | 0x3196..=0x319F
        // CJK Strokes
        | 0x31C0..=0x31E5
    )
}

/// `punctuation_2B00_31E5 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_2B00_31E5",
    boxed
)]
pub fn punctuation_2b00_31e5(v: u32) -> bool {
    if v < 0x2FF0 {
        punctuation_2b00_2fd5(v)
    } else {
        punctuation_2ff0_31e5(v)
    }
}

/// `punctuation_31EF_A60F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_31EF_A60F",
    boxed
)]
pub fn punctuation_31ef_a60f(v: u32) -> bool {
    matches!(v,
        // CJK Strokes
        0x31EF
        // Enclosed CJK Letters and Months
        | 0x3200..=0x321E
        | 0x322A..=0x3247
        | 0x3250
        | 0x3260..=0x327F
        | 0x328A..=0x32B0
        | 0x32C0..=0x32FF
        // CJK Compatibility
        | 0x3300..=0x33FF
        // Yijing Hexagram Symbols
        | 0x4DC0..=0x4DFF
        // Yi Radicals
        | 0xA490..=0xA4C6
        // Lisu
        | 0xA4FE..=0xA4FF
        // Vai
        | 0xA60D..=0xA60F
    )
}

/// `punctuation_A673_A8FC v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_A673_A8FC",
    boxed
)]
pub fn punctuation_a673_a8fc(v: u32) -> bool {
    matches!(v,
        // Cyrillic Extended-B
        0xA673
        | 0xA67E
        // Bamum
        | 0xA6F2..=0xA6F7
        // Modifier Tone Letters
        | 0xA700..=0xA716
        // Latin Extended-D
        | 0xA720..=0xA721
        | 0xA789..=0xA78A
        // Syloti Nagri
        | 0xA828..=0xA82B
        // Common Indic Number Forms
        | 0xA836..=0xA839
        // Phags-pa
        | 0xA874..=0xA877
        // Saurashtra
        | 0xA8CE..=0xA8CF
        // Devanagari Extended
        | 0xA8F8..=0xA8FA
        | 0xA8FC
    )
}

/// `punctuation_31EF_A8FC v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_31EF_A8FC",
    boxed
)]
pub fn punctuation_31ef_a8fc(v: u32) -> bool {
    if v < 0xA673 {
        punctuation_31ef_a60f(v)
    } else {
        punctuation_a673_a8fc(v)
    }
}

/// `punctuation_2B00_A8FC v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_2B00_A8FC",
    boxed
)]
pub fn punctuation_2b00_a8fc(v: u32) -> bool {
    if v < 0x31EF {
        punctuation_2b00_31e5(v)
    } else {
        punctuation_31ef_a8fc(v)
    }
}

/// `punctuation_1C7E_A8FC v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1C7E_A8FC",
    boxed
)]
pub fn punctuation_1c7e_a8fc(v: u32) -> bool {
    if v < 0x2B00 {
        punctuation_1c7e_2aff(v)
    } else {
        punctuation_2b00_a8fc(v)
    }
}

/// `punctuation_00A1_A8FC v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_00A1_A8FC",
    boxed
)]
pub fn punctuation_00a1_a8fc(v: u32) -> bool {
    if v < 0x1C7E {
        punctuation_00a1_1c3f(v)
    } else {
        punctuation_1c7e_a8fc(v)
    }
}

/// `punctuation_A92E_ABEB v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_A92E_ABEB",
    boxed
)]
pub fn punctuation_a92e_abeb(v: u32) -> bool {
    matches!(v,
        // Kayah Li
        0xA92E..=0xA92F
        // Rejang
        | 0xA95F
        // Javanese
        | 0xA9C1..=0xA9CD
        | 0xA9DE..=0xA9DF
        // Cham
        | 0xAA5C..=0xAA5F
        // Myanmar Extended-A
        | 0xAA77..=0xAA79
        // Tai Viet
        | 0xAADE..=0xAADF
        // Meetei Mayek Extensions
        | 0xAAF0..=0xAAF1
        // Latin Extended-E
        | 0xAB5B
        | 0xAB6A..=0xAB6B
        // Meetei Mayek
        | 0xABEB
    )
}

/// `punctuation_FB29_FF0F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_FB29_FF0F",
    boxed
)]
pub fn punctuation_fb29_ff0f(v: u32) -> bool {
    matches!(v,
        // Alphabetic Presentation Forms
        0xFB29
        // Arabic Presentation Forms-A
        | 0xFBB2..=0xFBD2
        | 0xFD3E..=0xFD4F
        | 0xFD90..=0xFD91
        | 0xFDC8..=0xFDCF
        | 0xFDFC..=0xFDFF
        // Vertical Forms
        | 0xFE10..=0xFE19
        // CJK Compatibility Forms
        | 0xFE30..=0xFE4F
        // Small Form Variants
        | 0xFE50..=0xFE52
        | 0xFE54..=0xFE66
        | 0xFE68..=0xFE6B
        // Halfwidth and Fullwidth Forms
        | 0xFF01..=0xFF0F
    )
}

/// `punctuation_A92E_FF0F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_A92E_FF0F",
    boxed
)]
pub fn punctuation_a92e_ff0f(v: u32) -> bool {
    if v < 0xFB29 {
        punctuation_a92e_abeb(v)
    } else {
        punctuation_fb29_ff0f(v)
    }
}

/// `punctuation_FF1A_101A0 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_FF1A_101A0",
    boxed
)]
pub fn punctuation_ff1a_101a0(v: u32) -> bool {
    matches!(v,
        // Halfwidth and Fullwidth Forms
        0xFF1A..=0xFF20
        | 0xFF3B..=0xFF40
        | 0xFF5B..=0xFF65
        | 0xFFE0..=0xFFE6
        | 0xFFE8..=0xFFEE
        // Specials
        | 0xFFFC..=0xFFFD
        // Aegean Numbers
        | 0x10100..=0x10102
        | 0x10137..=0x1013F
        // Ancient Greek Numbers
        | 0x10179..=0x10189
        | 0x1018C..=0x1018E
        // Ancient Symbols
        | 0x10190..=0x1019C
        | 0x101A0
    )
}

/// `punctuation_101D0_10AF6 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_101D0_10AF6",
    boxed
)]
pub fn punctuation_101d0_10af6(v: u32) -> bool {
    matches!(v,
        // Phaistos Disc
        0x101D0..=0x101FC
        // Ugaritic
        | 0x1039F
        // Old Persian
        | 0x103D0
        // Caucasian Albanian
        | 0x1056F
        // Imperial Aramaic
        | 0x10857
        // Palmyrene
        | 0x10877..=0x10878
        // Phoenician
        | 0x1091F
        // Lydian
        | 0x1093F
        // Kharoshthi
        | 0x10A50..=0x10A58
        // Old South Arabian
        | 0x10A7F
        // Manichaean
        | 0x10AC8
        | 0x10AF0..=0x10AF6
    )
}

/// `punctuation_FF1A_10AF6 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_FF1A_10AF6",
    boxed
)]
pub fn punctuation_ff1a_10af6(v: u32) -> bool {
    if v < 0x101D0 {
        punctuation_ff1a_101a0(v)
    } else {
        punctuation_101d0_10af6(v)
    }
}

/// `punctuation_A92E_10AF6 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_A92E_10AF6",
    boxed
)]
pub fn punctuation_a92e_10af6(v: u32) -> bool {
    if v < 0xFF1A {
        punctuation_a92e_ff0f(v)
    } else {
        punctuation_ff1a_10af6(v)
    }
}

/// `punctuation_10B39_110C1 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_10B39_110C1",
    boxed
)]
pub fn punctuation_10b39_110c1(v: u32) -> bool {
    matches!(v,
        // Avestan
        0x10B39..=0x10B3F
        // Psalter Pahlavi
        | 0x10B99..=0x10B9C
        // Garay
        | 0x10D6E
        | 0x10D8E..=0x10D8F
        // Yezidi
        | 0x10EAD
        // Arabic Extended-C
        | 0x10EC9..=0x10ECA
        | 0x10ED0..=0x10ED8
        // Sogdian
        | 0x10F55..=0x10F59
        // Old Uyghur
        | 0x10F86..=0x10F89
        // Brahmi
        | 0x11047..=0x1104D
        // Kaithi
        | 0x110BB..=0x110BC
        | 0x110BE..=0x110C1
    )
}

/// `punctuation_11140_1145B v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_11140_1145B",
    boxed
)]
pub fn punctuation_11140_1145b(v: u32) -> bool {
    matches!(v,
        // Chakma
        0x11140..=0x11143
        // Mahajani
        | 0x11174..=0x11175
        // Sharada
        | 0x111C5..=0x111C8
        | 0x111CD
        | 0x111DB
        | 0x111DD..=0x111DF
        // Khojki
        | 0x11238..=0x1123D
        // Multani
        | 0x112A9
        // Tulu-Tigalari
        | 0x113D4..=0x113D5
        | 0x113D7..=0x113D8
        // Newa
        | 0x1144B..=0x1144F
        | 0x1145A..=0x1145B
    )
}

/// `punctuation_10B39_1145B v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_10B39_1145B",
    boxed
)]
pub fn punctuation_10b39_1145b(v: u32) -> bool {
    if v < 0x11140 {
        punctuation_10b39_110c1(v)
    } else {
        punctuation_11140_1145b(v)
    }
}

/// `punctuation_1145D_11A9C v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1145D_11A9C",
    boxed
)]
pub fn punctuation_1145d_11a9c(v: u32) -> bool {
    matches!(v,
        // Newa
        0x1145D
        // Tirhuta
        | 0x114C6
        // Siddham
        | 0x115C1..=0x115D7
        // Modi
        | 0x11641..=0x11643
        // Mongolian Supplement
        | 0x11660..=0x1166C
        // Takri
        | 0x116B9
        // Ahom
        | 0x1173C..=0x1173F
        // Dogra
        | 0x1183B
        // Dives Akuru
        | 0x11944..=0x11946
        // Nandinagari
        | 0x119E2
        // Zanabazar Square
        | 0x11A3F..=0x11A46
        // Soyombo
        | 0x11A9A..=0x11A9C
    )
}

/// `punctuation_11A9E_16A6F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_11A9E_16A6F",
    boxed
)]
pub fn punctuation_11a9e_16a6f(v: u32) -> bool {
    matches!(v,
        // Soyombo
        0x11A9E..=0x11AA2
        // Devanagari Extended-A
        | 0x11B00..=0x11B09
        // Sunuwar
        | 0x11BE1
        // Bhaiksuki
        | 0x11C41..=0x11C45
        // Marchen
        | 0x11C70..=0x11C71
        // Makasar
        | 0x11EF7..=0x11EF8
        // Kawi
        | 0x11F43..=0x11F4F
        // Tamil Supplement
        | 0x11FD5..=0x11FF1
        | 0x11FFF
        // Cuneiform Numbers and Punctuation
        | 0x12470..=0x12474
        // Cypro-Minoan
        | 0x12FF1..=0x12FF2
        // Mro
        | 0x16A6E..=0x16A6F
    )
}

/// `punctuation_1145D_16A6F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1145D_16A6F",
    boxed
)]
pub fn punctuation_1145d_16a6f(v: u32) -> bool {
    if v < 0x11A9E {
        punctuation_1145d_11a9c(v)
    } else {
        punctuation_11a9e_16a6f(v)
    }
}

/// `punctuation_10B39_16A6F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_10B39_16A6F",
    boxed
)]
pub fn punctuation_10b39_16a6f(v: u32) -> bool {
    if v < 0x1145D {
        punctuation_10b39_1145b(v)
    } else {
        punctuation_1145d_16a6f(v)
    }
}

/// `punctuation_A92E_16A6F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_A92E_16A6F",
    boxed
)]
pub fn punctuation_a92e_16a6f(v: u32) -> bool {
    if v < 0x10B39 {
        punctuation_a92e_10af6(v)
    } else {
        punctuation_10b39_16a6f(v)
    }
}

/// `punctuation_16AF5_1CEBF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_16AF5_1CEBF",
    boxed
)]
pub fn punctuation_16af5_1cebf(v: u32) -> bool {
    matches!(v,
        // Bassa Vah
        0x16AF5
        // Pahawh Hmong
        | 0x16B37..=0x16B3F
        | 0x16B44..=0x16B45
        // Kirat Rai
        | 0x16D6D..=0x16D6F
        // Medefaidrin
        | 0x16E97..=0x16E9A
        // Ideographic Symbols and Punctuation
        | 0x16FE2
        // Duployan
        | 0x1BC9C
        | 0x1BC9F
        // Symbols for Legacy Computing Supplement
        | 0x1CC00..=0x1CCEF
        | 0x1CCFA..=0x1CCFC
        | 0x1CD00..=0x1CEB3
        | 0x1CEBA..=0x1CEBF
    )
}

/// `punctuation_1CEC0_1D241 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1CEC0_1D241",
    boxed
)]
pub fn punctuation_1cec0_1d241(v: u32) -> bool {
    matches!(v,
        // Miscellaneous Symbols Supplement
        0x1CEC0..=0x1CED0
        | 0x1CED2..=0x1CED4
        | 0x1CEDD..=0x1CEFD
        // Znamenny Musical Notation
        | 0x1CF50..=0x1CFC3
        // Byzantine Musical Symbols
        | 0x1D000..=0x1D0F5
        // Musical Symbols
        | 0x1D100..=0x1D126
        | 0x1D129..=0x1D164
        | 0x1D16A..=0x1D16C
        | 0x1D183..=0x1D184
        | 0x1D18C..=0x1D1A9
        | 0x1D1AE..=0x1D1FF
        // Ancient Greek Musical Notation
        | 0x1D200..=0x1D241
    )
}

/// `punctuation_16AF5_1D241 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_16AF5_1D241",
    boxed
)]
pub fn punctuation_16af5_1d241(v: u32) -> bool {
    if v < 0x1CEC0 {
        punctuation_16af5_1cebf(v)
    } else {
        punctuation_1cec0_1d241(v)
    }
}

/// `punctuation_1D245_1D76F v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1D245_1D76F",
    boxed
)]
pub fn punctuation_1d245_1d76f(v: u32) -> bool {
    matches!(v,
        // Ancient Greek Musical Notation
        0x1D245
        // Musical Symbols Supplement
        | 0x1D253..=0x1D25A
        | 0x1D25D..=0x1D25E
        | 0x1D260..=0x1D27F
        // Tai Xuan Jing Symbols
        | 0x1D300..=0x1D356
        // Mathematical Alphanumeric Symbols
        | 0x1D6C1
        | 0x1D6DB
        | 0x1D6FB
        | 0x1D715
        | 0x1D735
        | 0x1D74F
        | 0x1D76F
    )
}

/// `punctuation_1D789_1E5FF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1D789_1E5FF",
    boxed
)]
pub fn punctuation_1d789_1e5ff(v: u32) -> bool {
    matches!(v,
        // Mathematical Alphanumeric Symbols
        0x1D789
        | 0x1D7A9
        | 0x1D7C3
        // Sutton SignWriting
        | 0x1D800..=0x1D9FF
        | 0x1DA37..=0x1DA3A
        | 0x1DA6D..=0x1DA74
        | 0x1DA76..=0x1DA83
        | 0x1DA85..=0x1DA8B
        // Miscellaneous Symbols and Arrows Extended
        | 0x1DB00..=0x1DB1C
        // Nyiakeng Puachue Hmong
        | 0x1E14F
        // Wancho
        | 0x1E2FF
        // Ol Onal
        | 0x1E5FF
    )
}

/// `punctuation_1D245_1E5FF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1D245_1E5FF",
    boxed
)]
pub fn punctuation_1d245_1e5ff(v: u32) -> bool {
    if v < 0x1D789 {
        punctuation_1d245_1d76f(v)
    } else {
        punctuation_1d789_1e5ff(v)
    }
}

/// `punctuation_16AF5_1E5FF v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_16AF5_1E5FF",
    boxed
)]
pub fn punctuation_16af5_1e5ff(v: u32) -> bool {
    if v < 0x1D245 {
        punctuation_16af5_1d241(v)
    } else {
        punctuation_1d245_1e5ff(v)
    }
}

/// `punctuation_1E95E_1F1AE v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1E95E_1F1AE",
    boxed
)]
pub fn punctuation_1e95e_1f1ae(v: u32) -> bool {
    matches!(v,
        // Adlam
        0x1E95E..=0x1E95F
        // Indic Siyaq Numbers
        | 0x1ECAC
        | 0x1ECB0
        // Ottoman Siyaq Numbers
        | 0x1ED2E
        // Arabic Mathematical Alphabetic Symbols
        | 0x1EEF0..=0x1EEF1
        // Mahjong Tiles
        | 0x1F000..=0x1F02B
        // Domino Tiles
        | 0x1F030..=0x1F093
        // Playing Cards
        | 0x1F0A0..=0x1F0AE
        | 0x1F0B1..=0x1F0BF
        | 0x1F0C1..=0x1F0CF
        | 0x1F0D1..=0x1F0F5
        // Enclosed Alphanumeric Supplement
        | 0x1F10D..=0x1F1AE
    )
}

/// `punctuation_1F1E6_1F6FC v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1F1E6_1F6FC",
    boxed
)]
pub fn punctuation_1f1e6_1f6fc(v: u32) -> bool {
    matches!(v,
        // Enclosed Alphanumeric Supplement
        0x1F1E6..=0x1F1FF
        // Enclosed Ideographic Supplement
        | 0x1F200..=0x1F202
        | 0x1F210..=0x1F23B
        | 0x1F240..=0x1F248
        | 0x1F250..=0x1F251
        | 0x1F260..=0x1F265
        // Miscellaneous Symbols and Pictographs
        | 0x1F300..=0x1F5FF
        // Emoticons
        | 0x1F600..=0x1F64F
        // Ornamental Dingbats
        | 0x1F650..=0x1F67F
        // Transport and Map Symbols
        | 0x1F680..=0x1F6D9
        | 0x1F6DC..=0x1F6EC
        | 0x1F6F0..=0x1F6FC
    )
}

/// `punctuation_1E95E_1F6FC v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1E95E_1F6FC",
    boxed
)]
pub fn punctuation_1e95e_1f6fc(v: u32) -> bool {
    if v < 0x1F1E6 {
        punctuation_1e95e_1f1ae(v)
    } else {
        punctuation_1f1e6_1f6fc(v)
    }
}

/// `punctuation_1F700_1F8D8 v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1F700_1F8D8",
    boxed
)]
pub fn punctuation_1f700_1f8d8(v: u32) -> bool {
    matches!(v,
        // Alchemical Symbols
        0x1F700..=0x1F77F
        // Geometric Shapes Extended
        | 0x1F780..=0x1F7DB
        | 0x1F7E0..=0x1F7EB
        | 0x1F7F0..=0x1F7FF
        // Supplemental Arrows-C
        | 0x1F800..=0x1F80B
        | 0x1F810..=0x1F847
        | 0x1F850..=0x1F859
        | 0x1F860..=0x1F887
        | 0x1F890..=0x1F8AD
        | 0x1F8B0..=0x1F8BB
        | 0x1F8C0..=0x1F8C1
        | 0x1F8D0..=0x1F8D8
    )
}

/// `punctuation_1F900_1FBFA v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1F900_1FBFA",
    boxed
)]
pub fn punctuation_1f900_1fbfa(v: u32) -> bool {
    matches!(v,
        // Supplemental Symbols and Pictographs
        0x1F900..=0x1F9FF
        // Chess Symbols
        | 0x1FA00..=0x1FA57
        | 0x1FA60..=0x1FA6D
        // Symbols and Pictographs Extended-A
        | 0x1FA70..=0x1FA7C
        | 0x1FA80..=0x1FAC6
        | 0x1FAC8
        | 0x1FACC..=0x1FADD
        | 0x1FADF..=0x1FAEB
        | 0x1FAEF..=0x1FAFA
        // Symbols for Legacy Computing
        | 0x1FB00..=0x1FB92
        | 0x1FB94..=0x1FBEF
        | 0x1FBFA
    )
}

/// `punctuation_1F700_1FBFA v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1F700_1FBFA",
    boxed
)]
pub fn punctuation_1f700_1fbfa(v: u32) -> bool {
    if v < 0x1F900 {
        punctuation_1f700_1f8d8(v)
    } else {
        punctuation_1f900_1fbfa(v)
    }
}

/// `punctuation_1E95E_1FBFA v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_1E95E_1FBFA",
    boxed
)]
pub fn punctuation_1e95e_1fbfa(v: u32) -> bool {
    if v < 0x1F700 {
        punctuation_1e95e_1f6fc(v)
    } else {
        punctuation_1f700_1fbfa(v)
    }
}

/// `punctuation_16AF5_1FBFA v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_16AF5_1FBFA",
    boxed
)]
pub fn punctuation_16af5_1fbfa(v: u32) -> bool {
    if v < 0x1E95E {
        punctuation_16af5_1e5ff(v)
    } else {
        punctuation_1e95e_1fbfa(v)
    }
}

/// `punctuation_A92E_1FBFA v`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_A92E_1FBFA",
    boxed
)]
pub fn punctuation_a92e_1fbfa(v: u32) -> bool {
    if v < 0x16AF5 {
        punctuation_a92e_16a6f(v)
    } else {
        punctuation_16af5_1fbfa(v)
    }
}

/// `punctuation_00A1_1FBFA v`: the root of the tree.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CharacterClasses.0.Lean.Markdown.punctuation_00A1_1FBFA",
    boxed
)]
pub fn punctuation_00a1_1fbfa(v: u32) -> bool {
    if v < 0xA92E {
        punctuation_00a1_a8fc(v)
    } else {
        punctuation_a92e_1fbfa(v)
    }
}

/// `isUnicodePunctuation c`: whether `c` is in the `P` (punctuation) or `S` (symbol) general
/// categories of Unicode 18.0.0, CommonMark's Unicode punctuation.
#[lean_obj::lean_export("Lean.Markdown.isUnicodePunctuation", boxed)]
pub fn is_unicode_punctuation(c: char) -> bool {
    let v = c as u32;
    if v < 0x80 {
        // Basic Latin
        matches!(v, 0x0021..=0x002F | 0x003A..=0x0040 | 0x005B..=0x0060 | 0x007B..=0x007E)
    } else {
        punctuation_00a1_1fbfa(v)
    }
}

/// `isUnicodeWhitespace c`: whether `c` is in the `Zs` general category (seventeen characters in
/// Unicode 18.0.0), or is a tab, line feed, form feed or carriage return.
#[lean_obj::lean_export("Lean.Markdown.isUnicodeWhitespace", boxed)]
pub fn is_unicode_whitespace(c: char) -> bool {
    match c {
        ' ' | '\t' | '\n' | '\x0C' | '\r' => true,
        // The no-break space, the Ogham space mark, the narrow no-break space, the medium
        // mathematical space, and the ideographic space.
        '\u{00A0}' | '\u{1680}' | '\u{202F}' | '\u{205F}' | '\u{3000}' => true,
        // The en quad through the hair space.
        _ => ('\u{2000}'..='\u{200A}').contains(&c),
    }
}
