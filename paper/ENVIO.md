# Lista para enviar a *Inverse Problems* (IOP Publishing)

El manuscrito es [`main.pdf`](main.pdf) (24 páginas) y la carta, [`cover_letter.pdf`](cover_letter.pdf). En los `.tex`, lo que falta por rellenar
está entre corchetes y en negrita: busca `\todo{`. Al terminar, `grep '\\todo{' main.tex cover_letter.tex` no debe devolver nada.

## Lo que solo puedes hacer tú

- [ ] **Autores**: nombre, institución y correo de contacto (y ORCID, que pide el formulario). Una IA no puede figurar como autora.
- [ ] **Uso de IA**: rellenar las versiones de Claude Code, ChatGPT y Codex, describir qué habéis comprobado vosotros y confirmar la frase de
      responsabilidad. Tiene que ser verdad: quien firme debe poder defender cada demostración ante un revisor.
- [ ] **Financiación** y **conflicto de intereses**.
- [ ] **Agradecimiento** a la persona que revisó el trabajo, con su permiso.
- [ ] **Leer los originales** de seis trabajos citados que aquí solo se han visto por resúmenes o citas: Huber (1975), Huang y Studden (1988),
      Spruill (1984), Salzer (1960), Rivlin (1975), Hoel y Levine (1964). Si alguno contradice lo que dice el artículo (secciones 1.2 y 5 y apéndice A), corregirlo.
- [ ] **Licencia del repositorio**: no tiene ninguna, y sin ella nadie puede reutilizar el código legalmente. Lo habitual es MIT o Apache 2.0.
      `iopart.cls` e `iopart12.clo` son de IOP, con licencia LPPL.
- [ ] **DOI de los datos** (recomendable): publicar una versión en GitHub con Zenodo conectado y poner el DOI en «Data availability statement».

## Al enviar

- [ ] Compilar: `pdflatex main.tex` tres veces.
- [ ] Subir **un solo PDF** con todo el manuscrito. Las fuentes `.tex` y las figuras se piden más adelante.
- [ ] Tipo de artículo: *Paper*. Elegir revisión *single-anonymous*. La doble anónima obligaría a quitar los autores y la dirección del repositorio.
- [ ] Palabras clave y códigos MSC: están en la primera página.
- [ ] Acceso abierto: es opcional y se paga. Publicar por suscripción no tiene coste.
- [ ] Comprobar en la web de la revista que las normas no han cambiado. Se consultaron en diciembre de 2026 mediante un buscador, porque la página de IOP no se podía abrir desde aquí.

## Cómo se ajusta a lo que pide la revista

| Requisito | Manuscrito |
|---|---|
| Resumen de 300 palabras como máximo, sin citas ni llamadas a figuras | 280 |
| Entre 16 y 25 páginas es lo habitual | 24 |
| Introducción que explique las aplicaciones | Sección 1 |
| Declaración de uso de IA en los agradecimientos, y mención en el texto | Agradecimientos y sección 1.3 |
| Declaración de disponibilidad de datos | Tras los agradecimientos |
| Bibliografía con un sistema coherente | Numerada, por orden alfabético |
| Plantilla propia (opcional) | `iopart`, 12 puntos |
