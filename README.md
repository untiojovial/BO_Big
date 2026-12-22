# RHEO-OED: ¿sólido o líquido lento?

Cuánto se puede saber, midiendo G′ y G″ a unas pocas frecuencias, sobre la fracción de rigidez que un
material conserva para siempre (θ), y qué frecuencias conviene medir.

- **Artículo (inglés, con demostraciones):** [`paper/main.pdf`](paper/main.pdf), preparado para la revista *Inverse Problems*.
  Lo que falta antes de enviarlo está en [`paper/ENVIO.md`](paper/ENVIO.md)
- **Código:** `src/rheo_oed/` · **Experimentos:** `experiments/` · **Resultados:** `results/`

## Resultados

S = {0} ∪ [a, b] son las tasas de relajación admisibles; ω_min es la frecuencia más baja medible.

1. **Sin ruido.** La ambigüedad máxima es `sech²(Σ h(ω_j))`, con `h` explícita. Demostrado.
2. **Sin conocer G(0)**, que es lo habitual: `sech²(Σ h(ω_j) + h(∞)/2)`, relativa a G′ en una frecuencia de referencia. Demostrado.
3. **Con ruido ε.** La ambigüedad es *exactamente* `Δ₀ + 2ε‖g‖₁` hasta un umbral ε* calculable. Demostrado.
4. **Ley de frecuencias óptimas (ε → 0), para cualquier n:** `ω_j − ω_min ∝ sin²((j−1)π/2n)`. Son los extremos del
   polinomio de Chebyshev T_n menos el último. La proporción 1:2 es el caso n = 3; con n = 5 aparece la razón áurea. Demostrado.
   El patrón ya se había publicado en otros campos (ver «Novedad»).
5. **Reparto de repeticiones:** 1/3, 1/2 y 1/6 para tres frecuencias; fórmula general en el artículo.
6. **Límite para cualquier barrido.** Aunque se midan *todas* las frecuencias por encima de ω_min, la ambigüedad es del orden de `ε^γ`.
   Con tasas sin cota superior, `γ = (2/π)·arccos tan(½·arctan(ω_min/a))`; con `b` finito, un cociente de integrales elípticas.
   Con `⌈M·log(1/ε)⌉` frecuencias explícitas la ambigüedad es como mucho `C·ε^γ`, con `C = (4+2√2)·e^((1−γ)/M)`. Demostrado.

   | ω_min / a | γ | Diez veces más precisión divide ε^γ entre |
   |---|---|---|
   | 1 | 0,728 | 5,3 |
   | 10 | 0,280 | 1,9 |
   | 100 | 0,090 | 1,23 |
   | 1000 | 0,028 | 1,07 |

7. **Ley universal.** El patrón de la ley 4 vale para cualquier familia suave de medidas que cumpla una condición de no degeneración. Para
   lecturas reales la escala es `4(ε/|m|)^(1/n)`, con un único número `m`. La razón: los dos materiales más difíciles de distinguir se
   diferencian justo en un polinomio de Chebyshev, y se mide en sus picos. Demostrado.
8. **Tiempos óptimos en un ensayo de relajación.** Para predecir G(T) más allá de la duración t_max del ensayo:
   `t_max − t_j ≈ 4(ε/|m|)^(1/n)·sin²((j−1)π/2n)`. No hace falta suponer una tasa mínima `a`. Demostrado.
9. **Sin poder justificar `a`:** θ no se puede certificar, pero sí G(T) a un plazo finito. Con un error del 1 % y un margen
   del 10 %, hasta T ≈ 2,2/ω_min; con un 0,1 %, hasta 5,3/ω_min. Es un cálculo numérico con cotas por ambos lados.

## Lo que no hay que prometer

- **Las leyes 4, 7 y 8 son asintóticas**, y del límite 6 solo es explícita la constante de la cota superior. Con un error del 1 % casi no aporta: si ω_min = 10a, un barrido denso deja un 83,6 % de
  ambigüedad y tres puntos logarítmicos un 84,1 %. Importa a partir de ~0,1 % de error (70,8 % → 55,7 % con tres frecuencias).
- **Frente a pasos iguales gana poco:** un 4 % del exceso con n = 3, y nunca más de un factor e/2 ≈ 1,36. Lo que de verdad cuenta es
  agrupar las frecuencias cerca de ω_min.
- **Certificar que algo *es* un sólido exige justificar `a`.**
- **La proporción 1:2 depende de cómo se mide el error.** Con error euclídeo total acotado y repeticiones iguales es 1:1,833.
- El teorema 1 y las funciones de Chebyshev racionales son herramientas clásicas.

## Novedad

| Resultado | Situación |
|---|---|
| Patrón sin²(jπ/2n) y reparto de repeticiones | **No es nuevo.** Krebsbach, Trauzettel y Calzona, *Phys. Rev. A* 106, 062436 (2022) |
| Que ese patrón es óptimo para extrapolar (teorema 14) | **No es nuevo.** Huber (1975), con la demostración corregida por Huang y Studden (1988), según el capítulo de Wiens (2015). Solo se aporta una demostración corta y su verificación en Lean |
| Acotar módulos a partir de datos ya medidos | **No es nuevo:** Eyre, Milton y Lakes, *Rheol. Acta* 41 (2002) 461–470 |
| Que el error de extrapolar siga una potencia de ε | **No es nuevo** como fenómeno: Demanet y Townsend (2019), Trefethen (2020), Grabovsky y Hovsepyan (2020, 2021) |
| Que exigir espectros positivos no mejore ese exponente | **No es nuevo:** Grabovsky y Hovsepyan, *SIAM J. Math. Anal.* 53 (2021) 6993–7023, para permitividades |
| Que la corrección por ruido empiece siendo lineal | **No es nuevo** en espacios de Hilbert: Hovsepyan (2021). Aquí es exacta hasta un umbral, para medidas positivas |
| Fórmula `sech²` y efecto exacto del ruido | No se han encontrado publicados |
| Exponente γ explícito para espectros positivos, y número y posición de las frecuencias que lo alcanzan | No se han encontrado publicados |
| Ley universal con escala `4(ε/\|m\|)^(1/n)`, y su aplicación a G* y a relajación | No se han encontrado publicadas |

**Faltan por leer** Huber (1975), Huang y Studden (1988), Spruill (1984), Salzer (1960), Rivlin (1975) y Hoel y Levine (1964): solo se han
visto resúmenes o citas. No encontrar algo no prueba que no exista.

## Datos reales

- **Poliisopreno** (Auhl et al. 2008, vía RepTate): fundidos que se sabe que fluyen. Si se ocultan las frecuencias bajas, más del
  80 % de G′ podría ser permanente a partir de unas 60 veces la tasa terminal.
- **PLA** (Bacova, Peponaki y Vlassopoulos, Zenodo 17288444, CC-BY 4.0): 13 barridos a temperatura fija. En el más frío de cada
  material ningún espectro positivo ajusta mejor que un 14–16 %: el modelo lineal y estacionario queda rechazado.

Los datos no se copian en este repositorio.

## Reproducir

```bash
pip install -e ".[test]"
pytest                                      # 61 tests, unos 15 segundos
python experiments/e1_certificates.py       # contraejemplo y cotas en aritmética racional exacta
python experiments/e2_formula_check.py      # 200 diseños aleatorios, 60 dígitos, y contraste con LP
python experiments/e3_law.py                # convergencia a la ley, n = 2..5
python experiments/e4_finite_noise.py       # comparación de diseños con ruido realista
python experiments/e5_limits.py             # límite de un barrido denso y de los barridos logarítmicos
python experiments/e7_finite_horizon.py     # predicción de G(T) sin suponer a
python experiments/e9_limit_and_universality.py  # límite ε^γ y ley universal, 40 dígitos
pip download RepTate==1.3.3 --no-deps -d data && unzip -q data/RepTate-*.whl -d data/reptate
python experiments/e6_real_polyisoprene.py data/reptate/RepTate-1.3.3.data/data/data/PI_LINEAR
python experiments/e8_real_pla.py data/pla  # con los dos ZIP de Zenodo 17288444 descomprimidos en data/pla
python experiments/figures.py
```

### Lean 4

Sin `sorry` y solo con los axiomas estándar. Demostrado para todo n y, donde aplica, para cualquier medida de probabilidad:

| Artículo | Lean |
|---|---|
| Teorema 1 (la regla afín es óptima), hasta un umbral de ruido | `affine_rule_optimal` |
| Teorema 2, caso calibrado | `closed_form` |
| Teorema 4 | `exact_ambiguity` |
| Lema 5, con unicidad y los pesos | `optimal_pattern`, `pattern_shares` |
| Teorema 6 (frecuencias óptimas con poco ruido): valor mínimo, con A y B explícitas, y diseños óptimos o casi óptimos (que exista un óptimo exacto no se formaliza) | `small_noise_value`, `small_noise_design` |
| Corolario 7 (separaciones iguales): cuánto se pierde, los valores para n = 3, 4, 5, siempre menos de e/2 y límite e/2 | `equal_gaps`, `equalRatio_values`, `equalRatio_lt`, `equalRatio_tendsto` |
| Corolario 8 (errores al azar y repeticiones): anchura mínima, frecuencias y reparto óptimos, y error típico al repetir | `random_errors_value`, `random_errors_design`, `randomWidth_eq` |
| Corolario 8 con números enteros de lecturas, cuando su total crece | `random_counts_value`, `random_counts_design` |
| Teorema 10 (ley universal): valor mínimo y diseños óptimos | `universal_value`, `universal_design` |
| Teorema 12 (relajación): predicción de G(T) y parte permanente | `prediction`, `permanent_part` |
| Teorema 13 (i) y (ii): el orden `ε^γ`, y que lo alcanzan `⌈M·log(1/ε)⌉` frecuencias | `fundamental_limit` |
| Teorema 13 (iii): frecuencias necesarias | `frequencies_needed` |
| Teorema 13 (iv): γ baja con b, su límite y su tamaño para a pequeña | `limit_exponent` |
| Teorema 14, con unicidad | `tilted_chebyshev_optimal` |
| Ejemplo exacto de la sección 3 | `readings_equal`, `every_estimator_errs` |

**No** están formalizados: el teorema 1 con ruido grande, el teorema 2 sin conocer G(0), el valor explícito del umbral ni
que exista un diseño óptimo exacto. Del teorema 13 faltan el valor de la constante C y la fórmula cerrada
del diseño: Mathlib no tiene funciones elípticas de Jacobi, así que la demostración formal usa pasos de Landen y una constante sin explicitar.

```bash
cd lean && lake exe cache get && lake build   # necesita elan; descarga Mathlib (varios GB)
```

## Pendiente

- Lo que indica [`paper/ENVIO.md`](paper/ENVIO.md): autores, declaraciones, licencia y lectura de los seis trabajos clásicos citados en «Novedad».
- Ensayo propio: una red entrecruzada y un fundido con meseta parecida.
