# Energy per atom of Morse clusters: lower bounds proved in Lean 4

For `V(r) = exp(2α(1 − r)) − 2 exp(α(1 − r))` (minimum −1 at r = 1) and any `N` points of ℝ³, counting each pair once:

**Σ V(|xᵢ − xⱼ|) ≥ −B · N**

| α | System | −B | Best crystal (numerical) |
|---|---|---|---|
| 3 | | −23.3969 | −22.8057 |
| 3.148 | sodium | −18.4529 | −17.9354 |
| 4.264 | silver | −9.5750 | −9.0596 |
| 6 | | −7.4643 | −6.8935 |
| 10 | | −6.9055 | −6.1128 |
| 13.62 | C₆₀ | −7.1092 | −6.0225 |
| 14 | | −7.1099 | −6.0191 |

The statements to read are the seven `morse_energy_…` theorems at the end of [MorseEnergy/Materials.lean](MorseEnergy/Materials.lean). They use Mathlib notions only. The written proof is in [paper.pdf](paper.pdf), archived with this code at [doi:10.5281/zenodo.25307896](https://doi.org/10.5281/zenodo.25307896).

## Check it

```bash
lake exe cache get
lake build
```

The build prints the axioms of each theorem: `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` and no `native_decide`.

## Files

| File | Content |
|---|---|
| `Fourier.lean` | Fourier transform of `exp(−a‖x‖)` in ℝ³ |
| `PolyCheck.lean` | Positivity test for integer polynomials, with its correctness proof |
| `Main.lean` | General theorem: a certificate that passes the test gives a bound for every `N` |
| `Bounds.lean` | Certificates for α = 3, 6, 10, 14, and two altered certificates that are rejected |
| `Materials.lean` | Certificates for sodium, silver and C₆₀, and the final statements |
| `certificates/` | The certificates as JSON and the scripts that search for them (not part of the proof) |

## Credit

The method is classical: functions of positive type (Fisher–Ruelle) and linear programming bounds (Cohn–Elkies, Cohn–Kumar). Vinkó and Neumaier (2007) note that a minorant of positive type suffices for Morse clusters.

The exploration was conceived and directed by Horacio Pérez-Sánchez (BIO-HPC, UCAM Universidad Católica de Murcia). Claude (Anthropic) proposed the problem, the bounds and the method, computed the certificates and wrote the Lean proof under that direction. The work has not been peer reviewed.

## License

Code: MIT ([LICENSE](LICENSE)). `paper.pdf` and `paper.tex`: CC BY 4.0.
