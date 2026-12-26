//! `meta-fuzz` (spec 027 FR71): random questions to `Meta` in random order, thousands in one process, most of them more than once, each in
//! one of sixteen environments in which the same names mean something else, and under other options. The questions are those of a test of
//! ours, whose last command this file writes with numbers of its own.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use slean_base::random::Random;
use std::time::Duration;

/// The questions, and the command that asks them.
const QUESTIONS: &str =
    include_str!("../../../../tests/lean/meta/random_metavariable_contexts.lean");
const ASKS: &str = "\nrun_cmd ";

/// How many processes ask, and how many questions each.
const PROCESSES: usize = 60;
const EACH: usize = 10_000;

/// The seed when none is given (`--seed`; each full check gives a new one, spec 004 FR82).
const SEED: u64 = 0x5eed_0e1a_b0c4_2026;

/// How many different questions a process draws from, and how large their terms are, by its number's rest: the more there are, the seldomer one
/// comes back, and the more is read between.
const KINDS: [(usize, usize); 4] = [(300, 4), (1000, 6), (3000, 4), (30_000, 5)];

/// Process `i`.
fn program(seed: u64, i: usize) -> String {
    let (what, _) = QUESTIONS.split_once(ASKS).expect("its commands");
    let first = Random::of_case(seed, i as u64).below(1_000_000_000);
    let (most, size) = KINDS[i % KINDS.len()];
    format!(
        "{what}{ASKS}Elab.Command.liftCoreM (MF.inAnyOrder (seed := {first}) (n := {EACH}) (most := {most}) (size := {size}))\n"
    )
}

/// The questions that slean 1.21.0 answers otherwise than stock Lean 4.37.0: by asking each of the 34,000 that a process can draw, in each of the
/// sixteen environments with every choice of the constants that come later, under each of the options (32,640,000 in all). Each by the size
/// of its terms, its number, and the hashes of what stock Lean answers and slean. Where these are one, slean takes fewer names for it; where they
/// are two, a variable's value holds another variable that has a value, and each side's answer is the same with the values put in, asked of all of
/// them. (DIFFERENCES.md, "Generated metavariable and unique IDs".)
///
/// The first two are asked in a run with others alone, which those askings didn't make. 75: fewer names. 179: `match_expr` at the head of a condition that
/// Lean 4.37.0 decides while it unfolds a definition goes through a variable's value there, and slean's doesn't.
///
/// Difference-Approved: coordinator, Dec 26 2026. Both are faults of slean's, older than this list, and each entry goes with its repair.
const KNOWN: &[(usize, u64, u64, u64)] = &[
    (
        4,
        75,
        6_882_662_220_199_198_642,
        6_882_662_220_199_198_642,
    ),
    (
        4,
        179,
        4_465_316_820_589_469_549,
        11_888_973_253_214_976_012,
    ),
    (4, 980, 882_554_312_901_904_637, 882_554_312_901_904_637),
    (
        4,
        980,
        15_318_536_131_042_781_426,
        15_318_536_131_042_781_426,
    ),
    (
        4,
        2956,
        2_316_857_691_563_088_353,
        2_316_857_691_563_088_353,
    ),
    (
        4,
        2956,
        11_484_030_707_781_785_587,
        11_484_030_707_781_785_587,
    ),
    (5, 980, 882_554_312_901_904_637, 882_554_312_901_904_637),
    (
        5,
        980,
        15_318_536_131_042_781_426,
        15_318_536_131_042_781_426,
    ),
    (
        5,
        1097,
        12_697_091_983_823_369_306,
        12_697_091_983_823_369_306,
    ),
    (
        5,
        2058,
        14_769_003_260_653_541_229,
        14_769_003_260_653_541_229,
    ),
    (
        5,
        2773,
        8_952_828_267_480_811_135,
        8_952_828_267_480_811_135,
    ),
    (
        5,
        2956,
        2_316_857_691_563_088_353,
        2_316_857_691_563_088_353,
    ),
    (
        5,
        2956,
        11_484_030_707_781_785_587,
        11_484_030_707_781_785_587,
    ),
    (
        5,
        4616,
        12_622_933_117_647_796_904,
        13_150_819_317_356_478_116,
    ),
    (
        5,
        6306,
        7_298_541_329_948_196_110,
        7_298_541_329_948_196_110,
    ),
    (
        5,
        6548,
        10_224_811_182_523_348_334,
        10_224_811_182_523_348_334,
    ),
    (
        5,
        6548,
        18_302_384_102_169_153_880,
        18_302_384_102_169_153_880,
    ),
    (
        5,
        7307,
        11_662_292_377_103_675_488,
        11_662_292_377_103_675_488,
    ),
    (
        5,
        7654,
        11_492_735_518_634_435_460,
        11_492_735_518_634_435_460,
    ),
    (
        5,
        9431,
        18_380_231_909_736_746_013,
        18_380_231_909_736_746_013,
    ),
    (
        5,
        12_306,
        2_611_855_131_868_591_429,
        2_611_855_131_868_591_429,
    ),
    (
        5,
        12_306,
        7_304_825_994_278_588_748,
        7_304_825_994_278_588_748,
    ),
    (
        5,
        12_798,
        17_760_237_509_755_903_625,
        17_760_237_509_755_903_625,
    ),
    (
        5,
        16_190,
        2_042_497_663_080_443_859,
        1_203_077_780_851_168_321,
    ),
    (
        5,
        16_192,
        8_368_633_720_076_418_528,
        8_368_633_720_076_418_528,
    ),
    (
        5,
        17_324,
        11_337_086_840_412_864_731,
        11_337_086_840_412_864_731,
    ),
    (
        5,
        17_756,
        1_352_327_474_824_769_503,
        1_352_327_474_824_769_503,
    ),
    (
        5,
        17_756,
        1_359_642_375_737_673_386,
        1_359_642_375_737_673_386,
    ),
    (
        5,
        18_886,
        18_257_878_719_738_849_177,
        18_257_878_719_738_849_177,
    ),
    (
        5,
        19_186,
        14_450_646_459_888_246_972,
        14_450_646_459_888_246_972,
    ),
    (
        5,
        19_574,
        11_061_319_633_427_229_507,
        666_333_537_140_905_389,
    ),
    (
        5,
        19_574,
        13_608_906_018_550_923_918,
        15_760_350_363_396_346_684,
    ),
    (
        5,
        19_983,
        5_794_798_597_158_509_923,
        2_394_052_204_761_672_167,
    ),
    (
        5,
        21_110,
        4_012_710_337_204_312_291,
        4_012_710_337_204_312_291,
    ),
    (
        5,
        21_110,
        17_252_225_819_932_498_981,
        17_252_225_819_932_498_981,
    ),
    (
        5,
        22_848,
        8_464_138_258_909_704_532,
        8_464_138_258_909_704_532,
    ),
    (
        5,
        22_983,
        16_827_987_478_333_432_319,
        16_827_987_478_333_432_319,
    ),
    (
        5,
        23_117,
        2_669_258_307_320_492_452,
        2_669_258_307_320_492_452,
    ),
    (
        5,
        25_302,
        2_215_653_803_595_831_937,
        17_846_390_886_246_511_581,
    ),
    (
        5,
        25_302,
        14_187_981_776_407_950_327,
        6_284_215_256_949_410_375,
    ),
    (
        5,
        27_039,
        12_308_389_724_602_364_689,
        12_308_389_724_602_364_689,
    ),
    (5, 29_316, 72_225_384_656_139_439, 72_225_384_656_139_439),
    (
        5,
        29_316,
        11_995_620_271_809_102_183,
        11_995_620_271_809_102_183,
    ),
    (
        5,
        29_400,
        13_988_940_291_987_057_628,
        13_988_940_291_987_057_628,
    ),
    (
        6,
        284,
        10_582_318_641_300_396_007,
        10_582_318_641_300_396_007,
    ),
    (6, 479, 7_600_084_065_342_806_550, 7_600_084_065_342_806_550),
    (6, 514, 4_845_586_244_366_618_898, 4_845_586_244_366_618_898),
    (
        6,
        607,
        16_891_979_103_754_361_190,
        4_093_312_235_966_463_521,
    ),
];

/// What a line says of a question.
#[derive(PartialEq, Eq)]
struct Said<'a> {
    /// Its place in the process, its number, its environment and its options, as the line has them.
    asked: &'a str,
    question: u64,
    answer: u64,
    names: u64,
}

impl Said<'_> {
    fn read(line: &str) -> Option<Said<'_>> {
        let (asked, says) = line.split_once(" says ")?;
        let (_, question) = asked.split_once(": ")?;
        let (answer, names) = says.split_once(" with ")?;
        Some(Said {
            asked,
            question: question.split_once(' ')?.0.parse().ok()?,
            answer: answer.parse().ok()?,
            names: names.strip_suffix(" names")?.parse().ok()?,
        })
    }
}

/// Whether stock Lean's line and slean's of the process `id` differ in what is [`KNOWN`] of the question and in nothing else.
pub fn is_known(id: &str, theirs: &str, ours: &str) -> bool {
    let process = id
        .strip_prefix("meta-fuzz/Q")
        .and_then(|i| i.strip_suffix(".lean"));
    let Some(i) = process.and_then(|i| i.parse::<usize>().ok()) else {
        return false;
    };
    let (Some(a), Some(b)) = (Said::read(theirs), Said::read(ours)) else {
        return false;
    };
    let (_, size) = KINDS[i % KINDS.len()];
    let as_listed = match a.answer == b.answer {
        true => b.names < a.names,
        false => b.names == a.names,
    };
    a.asked == b.asked && as_listed && KNOWN.contains(&(size, a.question, a.answer, b.answer))
}

pub struct MetaFuzz;

impl Corpus for MetaFuzz {
    fn name(&self) -> &'static str {
        "meta-fuzz"
    }

    fn description(&self) -> &'static str {
        "random questions to Meta in random order in one process, under other environments and options (spec 027 FR71): each answer compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let root = ctx.work.join("meta-fuzz");
        let seed = opts.seed.unwrap_or(SEED);
        let mut items = vec![];
        for i in 0..PROCESSES {
            let file = format!("Q{i:02}.lean");
            let id = format!("meta-fuzz/{file}");
            if !opts.selects(&id) {
                continue;
            }
            // One directory a process: each side runs in a fresh copy of it.
            let dir = root.join(format!("Q{i:02}"));
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = dir.join(&file);
            std::fs::write(&path, program(seed, i))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir,
                    copy: true,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec![file],
                    },
                    expect: vec![],
                    output: OutputMode::Questions,
                    inputs: vec![path],
                    timeout: Duration::from_secs(600),
                }),
                cost: 20.0,
                serial: false,
            });
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{PROCESSES} processes of {EACH} questions each, from seed {seed}, under {}",
                root.display()
            )],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR71: a seed's processes ask the same on every run, other things than each other and than another seed's, and nothing but
    /// what their last command says.
    #[test]
    fn a_seeds_questions_are_the_same_on_every_run() {
        assert_eq!(program(SEED, 7), program(SEED, 7));
        assert_ne!(program(SEED, 7), program(SEED + 1, 7));
        assert_ne!(program(SEED, 7), program(SEED, 11));
        assert_eq!(program(SEED, 7).matches(ASKS).count(), 1);
    }

    /// spec 027 FR71: a known question is excused with exactly its two answers: with fewer names where they are one and with as many where they
    /// aren't, in a process of its size. No other question is, nor another answer to it, nor what the other side says.
    #[test]
    fn a_known_question_excuses_itself_alone() {
        for (size, question, theirs, ours) in KNOWN {
            let i = KINDS.iter().position(|(_, s)| s == size).unwrap();
            let line = |question: u64, answer: u64, names: u64| {
                format!("17: {question} in 5 under 3 says {answer} with {names} names")
            };
            let is =
                |i: usize, a: &str, b: &str| is_known(&format!("meta-fuzz/Q{i:02}.lean"), a, b);
            let (a, more) = (line(*question, *theirs, 40), theirs == ours);
            let b = line(*question, *ours, if more { 39 } else { 40 });
            assert!(is(i, &a, &b) && is(i + 4, &a, &b), "{a} | {b}");
            assert!(!is(i, &b, &a), "the other way around: {a} | {b}");
            assert!(!is(i, &a, &line(*question, *ours, 41)));
            assert_eq!(is(i, &a, &line(*question, *ours, 39)), more);
            assert!(!is(i, &a, &line(*question, ours ^ 1, 39)));
            assert!(!is(i, &a, &line(*question, ours ^ 1, 40)));
            assert!(!is(i, &a, &b.replace(" in 5 ", " in 6 ")));
            assert!(!is(i, &a, "17: comes to the limit of heartbeats"));
            assert!(!is(
                i,
                &line(31_000, *theirs, 40),
                &b.replace(&format!("{question} in"), "31000 in")
            ));
            assert!(!is_known("lean-bench/Q01.lean", &a, &b));
        }
    }
}
