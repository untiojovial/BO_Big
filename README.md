# RHEO-OED: ¿sólido o líquido lento?

Cuánto se puede saber, midiendo G′ y G″ a unas pocas frecuencias, sobre la fracción de rigidez que un
material conserva para siempre (θ), y qué frecuencias conviene medir.

- **Artículo (inglés, con demostraciones):** [`paper/main.pdf`](paper/main.pdf)
- **Código:** `src/rheo_oed/` · **Experimentos:** `experiments/` · **Resultados:** `results/`

## Resultados

S = {0} ∪ [a, b] son las tasas de relajación admisibles; ω_min es la frecuencia más baja medible.

1. **Sin ruido.** La ambigüedad máxima es `sech²(Σ h(ω_j))`, con `h` explícita. Demostrado.
2. **Sin conocer G(0)**, que es lo habitual: `sech²(Σ h(ω_j) + h(∞)/2)`, relativa a G′ en una frecuencia de referencia. Demostrado.
3. **Con ruido ε.** La ambigüedad es *exactamente* `Δ₀ + 2ε‖g‖₁` hasta un umbral ε* calculable. Demostrado.
4. **Ley de frecuencias óptimas (ε → 0), para cualquier n:** `ω_j − ω_min ∝ sin²((j−1)π/2n)`. Son los extremos del
   polinomio de Chebyshev T_n menos el último. La proporción 1:2 es el caso n = 3; con n = 5 aparece la razón áurea. Demostrado.
   El patrón ya se había publicado en otro campo; lo nuevo es la demostración y que valga aquí (ver «Novedad»).
5. **Reparto de repeticiones:** 1/3, 1/2 y 1/6 para tres frecuencias; fórmula general en el artículo.
6. **Extrapolación de Richardson.** Los mismos nodos se usan desde 2022 para mitigar errores en ordenadores cuánticos, con su
   optimalidad comprobada solo en parte y numéricamente. Aquí se demuestra que son el único óptimo global, para todo n.
7. **Sin poder justificar `a`:** θ no se puede certificar, pero sí G(T) a un plazo finito. Con un error del 1 % y un margen
   del 10 %, hasta T ≈ 2,2/ω_min; con un 0,1 %, hasta 5,3/ω_min. Es un cálculo numérico con cotas por ambos lados.

## Lo que no hay que prometer

- **La ley es asintótica.** Con un error del 1 % casi no aporta: si ω_min = 10a, un barrido denso deja un 83,6 % de
  ambigüedad y tres puntos logarítmicos un 84,1 %. Importa a partir de ~0,1 % de error (70,8 % → 55,7 % con tres frecuencias).
- **Frente a pasos iguales gana poco:** un 4 % del exceso con n = 3, y nunca más de un factor e/2 ≈ 1,36. Lo que de verdad cuenta es
  agrupar las frecuencias cerca de ω_min.
- **Certificar que algo *es* un sólido exige justificar `a`.**
- **La proporción 1:2 depende de cómo se mide el error.** Con error euclídeo total acotado y repeticiones iguales es 1:1,833.
- El teorema 1 y las funciones de Chebyshev racionales son herramientas clásicas.

## Novedad

| Resultado | Situación |
|---|---|
| Patrón sin²(jπ/2n) y reparto de repeticiones | **No es nuevo.** Krebsbach, Trauzettel y Calzona, *Phys. Rev. A* 106, 062436 (2022), para extrapolar a ruido cero |
| Que ese patrón es el óptimo, y el único | No se ha encontrado demostrado. Los autores dejaron un paso comprobado solo numéricamente (n ≤ 1000) y admiten que podría haber otros mínimos |
| Fórmula cerrada `sech²`, efecto exacto del ruido y paso de la reología a ese patrón | No se han encontrado publicados |
| Acotar módulos a partir de datos ya medidos | No es nuevo: Eyre, Milton y Lakes, *Rheol. Acta* 41 (2002) 461–470. No optimizan frecuencias, y el error lo tratan por simulación |

Leídos en sus partes relevantes: los dos artículos citados y Mattei, Milton y Putinar (arXiv:2007.13964). **Faltan por leer**
Salzer (1960), Rivlin (1975) y Hoel y Levine (1964), de los que solo se ha visto el resumen o el título. No encontrar algo no
prueba que no exista.

## Datos reales

- **Poliisopreno** (Auhl et al. 2008, vía RepTate): fundidos que se sabe que fluyen. Si se ocultan las frecuencias bajas, más del
  80 % de G′ podría ser permanente a partir de unas 60 veces la tasa terminal.
- **PLA** (Bacova, Peponaki y Vlassopoulos, Zenodo 17288444, CC-BY 4.0): 13 barridos a temperatura fija. En el más frío de cada
  material ningún espectro positivo ajusta mejor que un 14–16 %: el modelo lineal y estacionario queda rechazado.

Los datos no se copian en este repositorio.

## Reproducir

```bash
pip install -e ".[test]"
pytest                                      # 46 tests, unos segundos
python experiments/e1_certificates.py       # contraejemplo y cotas en aritmética racional exacta
python experiments/e2_formula_check.py      # 200 diseños aleatorios, 60 dígitos, y contraste con LP
python experiments/e3_law.py                # convergencia a la ley, n = 2..5
python experiments/e4_finite_noise.py       # comparación de diseños con ruido realista
python experiments/e5_limits.py             # límite de un barrido denso y de los barridos logarítmicos
python experiments/e7_finite_horizon.py     # predicción de G(T) sin suponer a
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
| Lema 5, con unicidad | `optimal_pattern` |
| Teorema 10, con unicidad | `tilted_chebyshev_optimal` |
| Ejemplo exacto de la sección 2 | `readings_equal`, `every_estimator_errs` |

**No** están formalizados: el teorema 1 con ruido grande, el teorema 2 sin conocer G(0), el valor explícito del umbral y el
teorema 6 (el límite ε → 0).

```bash
cd lean && lake exe cache get && lake build   # necesita elan; descarga Mathlib (varios GB)
```

## Pendiente

- Leer Salzer (1960), Rivlin (1975) y Hoel y Levine (1964), que no se han podido abrir desde aquí.
- Revisión de las demostraciones por un matemático ajeno al proyecto.
- Ensayo propio: una red entrecruzada y un fundido con meseta parecida.
- Autoría del artículo (ahora hay un hueco).
