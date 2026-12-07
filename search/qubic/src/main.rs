mod board;
mod search;
mod sym;

use search::{parse_moves, x_to_move, Solver, Value};
use std::sync::{Arc, Mutex};
use std::time::Instant;

fn usage() -> ! {
    eprintln!(
        "usage:\n  qubic info                         lines, group order, cell orbits\n  \
         qubic eval  MOVES                  static eval of a position\n  \
         qubic compress CERT[,CERT] MOVES   strategic-only certificate to stdout\n  \
         qubic batch < FILE                 solve one MOVES string per line (--pairing: pairing rule only)\n  \
         qubic solve MOVES [--split] [--threads N] [--max-tt N] [--export FILE] [--export-dir DIR (with --split)]\n\
         MOVES is a comma list of cells, X first (e.g. \"1\" = X opens on 4-cube 1)."
    );
    std::process::exit(2)
}

fn arg_val(args: &[String], flag: &str, default: usize) -> usize {
    args.iter()
        .position(|a| a == flag)
        .map(|i| args.get(i + 1).and_then(|v| v.parse().ok()).unwrap_or_else(|| usage()))
        .unwrap_or(default)
}

fn verdict(r: (u64, u64)) -> &'static str {
    if r.0 == 0 {
        "XWIN"
    } else if r.1 == 0 {
        "NOT_XWIN"
    } else {
        "UNKNOWN"
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cmd = args.first().map(String::as_str).unwrap_or_else(|| usage());
    match cmd {
        "info" => {
            println!("lines {}", board::lines().len());
            println!("group {}", sym::group().len());
            for orb in sym::cell_orbits() {
                println!("orbit size {} degree {} cells {:?}", orb.len(), board::degree(orb[0]), orb);
            }
        }
        "eval" => {
            let (x, o) = parse_moves(args.get(1).unwrap_or_else(|| usage())).unwrap_or_else(|e| {
                eprintln!("{e}");
                std::process::exit(2)
            });
            let mut s = Solver::new(usize::MAX);
            print!("{}", board::render(x, o));
            println!("to_move {}", if x_to_move(x, o) { "X" } else { "O" });
            let v = s.eval(x, o);
            println!(
                "eval {}",
                match v {
                    Some(Value::XWin) => "XWIN",
                    Some(Value::NotXWin) => "NOT_XWIN",
                    None => "UNKNOWN",
                }
            );
        }
        "solve" => {
            let (x, o) = parse_moves(args.get(1).unwrap_or_else(|| usage())).unwrap_or_else(|e| {
                eprintln!("{e}");
                std::process::exit(2)
            });
            let max_tt = arg_val(&args, "--max-tt", 200_000_000);
            let threads = arg_val(&args, "--threads", 1);
            let split = args.iter().any(|a| a == "--split");
            let export_dir: Option<String> = args.iter().position(|a| a == "--export-dir").map(|i| args.get(i + 1).cloned().unwrap_or_else(|| usage()));
            if let Some(d) = &export_dir {
                std::fs::create_dir_all(d).unwrap();
            }
            let root = sym::canonical(x, o);
            let t0 = Instant::now();
            if !split {
                let mut s = Solver::new(max_tt);
                let r = s.solve(root);
                println!("result {} nodes {} tt {} secs {:.1}", verdict(r), s.nodes, s.tt.len(), t0.elapsed().as_secs_f64());
                if let Some(i) = args.iter().position(|a| a == "--export") {
                    if r.0 != 0 {
                        eprintln!("not proved; nothing to export");
                        std::process::exit(1);
                    }
                    let path = args.get(i + 1).unwrap_or_else(|| usage());
                    let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
                    let n = s.export(root, &mut f).unwrap();
                    println!("exported {n} positions to {path}");
                }
                return;
            }
            let kids = Solver::children(root.0, root.1);
            let is_or = x_to_move(root.0, root.1);
            println!("split {} canonical children ({} node)", kids.len(), if is_or { "OR" } else { "AND" });
            let queue = Arc::new(Mutex::new(kids.iter().copied().enumerate().collect::<Vec<_>>()));
            let results = Arc::new(Mutex::new(vec![None; kids.len()]));
            let mut hs = Vec::new();
            for _ in 0..threads {
                let q = queue.clone();
                let res = results.clone();
                let export_dir = export_dir.clone();
                hs.push(std::thread::spawn(move || loop {
                    let job = q.lock().unwrap().pop();
                    let Some((i, k)) = job else { break };
                    let t = Instant::now();
                    let mut s = Solver::new(max_tt);
                    let r = s.solve(k);
                    let diff = k.0 ^ root.0 | k.1 ^ root.1;
                    println!(
                        "child {i} {} nodes {} tt {} secs {:.1} x={:#018x} o={:#018x} new_bits={:#018x}",
                        verdict(r), s.nodes, s.tt.len(), t.elapsed().as_secs_f64(), k.0, k.1, diff
                    );
                    if let (Some(d), 0) = (&export_dir, r.0) {
                        let path = format!("{d}/child-{i:02}.txt");
                        let mut f = std::io::BufWriter::new(std::fs::File::create(&path).unwrap());
                        let n = s.export(k, &mut f).unwrap();
                        println!("child {i} exported {n} positions to {path}");
                    }
                    res.lock().unwrap()[i] = Some(r);
                }));
            }
            for h in hs {
                h.join().unwrap();
            }
            let res = results.lock().unwrap();
            let proved = res.iter().filter(|r| r.unwrap().0 == 0).count();
            let disproved = res.iter().filter(|r| r.unwrap().1 == 0).count();
            let overall = if is_or {
                if proved > 0 { "XWIN" } else if disproved == res.len() { "NOT_XWIN" } else { "UNKNOWN" }
            } else if proved == res.len() {
                "XWIN"
            } else if disproved > 0 {
                "NOT_XWIN"
            } else {
                "UNKNOWN"
            };
            println!(
                "result {overall} proved {proved} disproved {disproved} of {} secs {:.1}",
                res.len(),
                t0.elapsed().as_secs_f64()
            );
        }
        "compress" => {
            // Strategic-only certificate from a full one (see docs/strategic-format.md).
            let cert = args.get(1).unwrap_or_else(|| usage());
            let (x0, o0) = parse_moves(args.get(2).unwrap_or_else(|| usage())).unwrap_or_else(|e| {
                eprintln!("{e}");
                std::process::exit(2)
            });
            let mut full: rustc_hash::FxHashMap<(u64, u64), u8> = Default::default();
            for f in cert.split(',') {
                let text = std::fs::read_to_string(f).unwrap();
                for line in text.lines() {
                    let mut it = line.split_whitespace();
                    let x = u64::from_str_radix(it.next().unwrap(), 16).unwrap();
                    let o = u64::from_str_radix(it.next().unwrap(), 16).unwrap();
                    let m: u8 = it.next().unwrap().parse().unwrap();
                    full.entry((x, o)).or_insert(m);
                }
            }
            let mut s = Solver::new(usize::MAX);
            let mut seen: rustc_hash::FxHashSet<(u64, u64)> = Default::default();
            let mut stack = vec![sym::canonical(x0, o0)];
            let mut out = std::io::BufWriter::new(std::io::stdout().lock());
            let (mut entries, mut vcf_leaves, mut forced) = (0u64, 0u64, 0u64);
            use std::io::Write;
            while let Some((x, o)) = stack.pop() {
                if !seen.insert((x, o)) {
                    continue;
                }
                if x_to_move(x, o) {
                    if board::threats(x, o) != 0 {
                        continue;
                    }
                    if s.vcf(x, o) {
                        vcf_leaves += 1;
                        continue;
                    }
                    let ot = board::threats(o, x);
                    let m = if ot.count_ones() == 1 {
                        forced += 1;
                        ot.trailing_zeros() as u8
                    } else {
                        let Some(&m) = full.get(&(x, o)) else {
                            eprintln!("missing entry x={x:016x} o={o:016x}");
                            std::process::exit(1)
                        };
                        writeln!(out, "{x:016x} {o:016x} {m}").unwrap();
                        entries += 1;
                        m
                    };
                    let x2 = x | 1u64 << m;
                    if !board::lines().iter().any(|&l| l & x2 == l) {
                        stack.push(sym::canonical(x2, o));
                    }
                } else {
                    let mut ms = !(x | o);
                    while ms != 0 {
                        let c = 1u64 << ms.trailing_zeros();
                        ms &= ms - 1;
                        stack.push(sym::canonical(x, o | c));
                    }
                }
            }
            out.flush().unwrap();
            eprintln!("strategic entries {entries}, forced blocks {forced}, vcf leaves {vcf_leaves}, full entries {}", full.len());
        }
        "batch" => {
            // One MOVES string per stdin line; prints the solved verdict per line.
            use std::io::BufRead;
            let pairing_only = args.iter().any(|a| a == "--pairing");
            let mut s = Solver::new(usize::MAX);
            for line in std::io::stdin().lock().lines() {
                let line = line.unwrap();
                let (x, o) = parse_moves(&line).unwrap_or_else(|e| {
                    eprintln!("{e}");
                    std::process::exit(2)
                });
                if pairing_only {
                    println!("{}", if board::o_pairing_holds(x, o) { "O_HOLDS" } else { "NO_PAIRING" });
                    continue;
                }
                let r = s.solve(sym::canonical(x, o));
                println!("{}", verdict(r));
            }
        }
        _ => usage(),
    }
}
