use std::collections::{HashMap, HashSet};
use std::fmt;

/// Represents a logic term (Implicant).
/// `value` contains the bit values.
/// `mask` contains 1s where the value represents a dash ('-').
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Term {
    value: u32,
    mask: u32,
}

impl Term {
    fn new(value: u32) -> Self {
        Term { value, mask: 0 }
    }

    /// Check if two terms can be merged.
    /// Requirements:
    /// 1. Masks must be identical (dashes in same places).
    /// 2. Values must differ by exactly one bit.
    fn can_merge(&self, other: &Term) -> bool {
        if self.mask != other.mask {
            return false;
        }
        let diff = self.value ^ other.value;
        diff.count_ones() == 1
    }

    /// Merges two terms.
    /// The differing bit becomes a new dash in the mask.
    fn merge(&self, other: &Term) -> Term {
        let diff = self.value ^ other.value;
        Term {
            value: self.value & !diff, // Standardise value to 0 at the dash bit
            mask: self.mask | diff,
        }
    }

    /// Returns the number of '1's in the value (excluding masked bits).
    /// Used for grouping.
    fn ones_count(&self) -> u32 {
        (self.value & !self.mask).count_ones()
    }

    /// Checks if this term covers a specific original minterm.
    fn covers(&self, minterm: u32) -> bool {
        // A term covers a minterm if the non-masked bits match.
        // (minterm & !mask) == (value & !mask)
        (minterm & !self.mask) == (self.value & !self.mask)
    }
}

// Implement Display to print like "01-0"
impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Assuming 4 variables for this display example, 
        // but the logic works for any size.
        // We iterate from bit 3 down to 0.
        let num_vars = 4; 
        for i in (0..num_vars).rev() {
            let bit = 1 << i;
            if self.mask & bit != 0 {
                write!(f, "-")?;
            } else if self.value & bit != 0 {
                write!(f, "1")?;
            } else {
                write!(f, "0")?;
            }
        }
        Ok(())
    }
}

fn solve_quine_mccluskey(minterms: Vec<u32>) -> Vec<Term> {
    // Phase 1: Find Prime Implicants
    let mut primes: HashSet<Term> = HashSet::new();
    let mut groups: HashMap<u32, HashSet<Term>> = HashMap::new();

    // Initial grouping by number of ones
    for &m in &minterms {
        let t = Term::new(m);
        groups.entry(t.ones_count()).or_default().insert(t);
    }

    loop {
        let mut new_groups: HashMap<u32, HashSet<Term>> = HashMap::new();
        let mut merged_in_this_pass: HashSet<Term> = HashSet::new();
        let mut created_in_this_pass = false;

        // Sort keys to process groups (0 vs 1, 1 vs 2, etc.)
        let mut keys: Vec<u32> = groups.keys().cloned().collect();
        keys.sort();

        for i in 0..keys.len().saturating_sub(1) {
            let k1 = keys[i];
            let k2 = keys[i+1];
            
            // Only compare groups that differ by weight of 1
            if k2 != k1 + 1 { continue; }

            if let (Some(g1), Some(g2)) = (groups.get(&k1), groups.get(&k2)) {
                for t1 in g1 {
                    for t2 in g2 {
                        if t1.can_merge(t2) {
                            let new_term = t1.merge(t2);
                            new_groups.entry(new_term.ones_count())
                                .or_default()
                                .insert(new_term);
                            
                            merged_in_this_pass.insert(*t1);
                            merged_in_this_pass.insert(*t2);
                            created_in_this_pass = true;
                        }
                    }
                }
            }
        }

        // Identify terms that were NOT merged in this pass -> these are Prime
        for group in groups.values() {
            for term in group {
                if !merged_in_this_pass.contains(term) {
                    primes.insert(*term);
                }
            }
        }

        if !created_in_this_pass {
            break;
        }
        groups = new_groups;
    }

    // Phase 2: Solve Coverage (Find Essential Primes + Greedy Cover)
    // Map: Minterm -> List of Primes that cover it
    let mut coverage_map: HashMap<u32, Vec<Term>> = HashMap::new();
    let prime_list: Vec<Term> = primes.into_iter().collect();

    for &m in &minterms {
        for p in &prime_list {
            if p.covers(m) {
                coverage_map.entry(m).or_default().push(*p);
            }
        }
    }

    let mut solution: Vec<Term> = Vec::new();
    let mut uncovered_minterms: HashSet<u32> = minterms.iter().cloned().collect();

    // Step 2a: Find Essential Prime Implicants
    // (Columns in the chart with only one checkmark)
    let mut changed = true;
    while changed {
        changed = false;
        let mut essential_candidates = HashSet::new();

        // Find minterms covered by exactly 1 prime
        for m in &uncovered_minterms {
            if let Some(covering_primes) = coverage_map.get(m) {
                // Filter to keep only primes that are still relevant (not already in solution)
                // However, for this simplified logic, we just check the lookup.
                // If a minterm has only 1 covering prime available, that prime is essential.
                if covering_primes.len() == 1 {
                    essential_candidates.insert(covering_primes[0]);
                }
            }
        }

        for prime in essential_candidates {
            if !solution.contains(&prime) {
                solution.push(prime);
                // Remove all minterms covered by this essential prime
                let to_remove: Vec<u32> = uncovered_minterms.iter()
                    .filter(|&&m| prime.covers(m))
                    .cloned()
                    .collect();
                
                for m in to_remove {
                    uncovered_minterms.remove(&m);
                    // Also remove this minterm from the map so we don't process it again
                    coverage_map.remove(&m); 
                }
                changed = true;
            }
        }
        
        // Clean up coverage map: remove primes that are already in solution 
        // from the lists of remaining minterms
        for list in coverage_map.values_mut() {
            list.retain(|p| !solution.contains(p));
        }
    }

    // Step 2b: Greedy Cover for remaining terms (Petrick's Method approximation)
    // While there are uncovered minterms, pick the prime that covers the MOST of them.
    while !uncovered_minterms.is_empty() {
        // Find the prime that covers the most remaining minterms
        let mut best_prime: Option<Term> = None;
        let mut max_cover_count = 0;

        for prime in &prime_list {
            if solution.contains(prime) { continue; }

            let count = uncovered_minterms.iter()
                .filter(|&&m| prime.covers(m))
                .count();

            if count > max_cover_count {
                max_cover_count = count;
                best_prime = Some(*prime);
            }
        }

        if let Some(p) = best_prime {
            solution.push(p);
            let to_remove: Vec<u32> = uncovered_minterms.iter()
                .filter(|&&m| p.covers(m))
                .cloned()
                .collect();
            for m in to_remove {
                uncovered_minterms.remove(&m);
            }
        } else {
            // Should not happen if inputs are valid
            break;
        }
    }

    solution
}

fn main() {
    // Example: F(A,B,C,D) = Σ(0, 1, 2, 5, 6, 7, 8, 9, 10, 14)
    // This is a classic test case.
    let minterms = vec![0, 1, 2, 5, 6, 7, 8, 9, 10, 14];

    println!("Input Minterms: {:?}", minterms);
    let solution = solve_quine_mccluskey(minterms);

    println!("\nMinimal Terms:");
    for term in &solution {
        println!("{}", term);
    }
    
    // Logic verification for display:
    // 0,1,8,9 -> -00- (B'C')
    // 2,6,10,14 -> --10 (CD')
    // 1,5 -> 0-01 (A'C'D) -- might vary depending on greedy choice vs 5,7
    // 5,7 -> 01-1 (A'BD)
}