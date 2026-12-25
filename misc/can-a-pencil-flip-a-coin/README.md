# Can a Pencil Flip a Coin?

**Takayuki Kuriyama · Version 1 · 25 December 2026**  
Draft Note for *The American Mathematical Monthly*. Pending author review.

[Read the four-page note](main.pdf) · [LaTeX source](main.tex) · [Anonymous PDF](anonymous.pdf) · [Author PDF](named.pdf) · [Cover letter draft](cover-letter.pdf)

A triangular pencil can give a fair coin in an average of 3/2 rolls. The familiar rule fails to stop on the ternary expansion of 1/2. What changes if the only exception is the expansion of √2 − 1?

## Inside the note

1. **The pencil.** Every fair rule has an exception. A three-row table puts a single exception wherever we choose.
2. **The stopping words.** Erase the labels while keeping the decision of when to stop on every input. With probability-one termination, the attainable biases form a finite ternary grid for bounded lengths and the entire unit interval for unbounded lengths.
3. **The exceptions.** The possible exception sets are precisely the nonempty closed null sets in the space of digit sequences. The first prefix that rules out the set gives a simultaneous optimum on every input. An example with uncountably many irrational exceptions has mean cost arbitrarily close to 3/2.
4. **The grammar.** If the stopping language is context-free, rational exceptions are dense among all exceptions. For optimal rules, regularity, context-freeness and rationality of the unique exception are equivalent. This statement concerns the unlabelled stopping words.

The exposition connects [Kloeckner on dice simulation](https://perso.math.u-pem.fr/kloeckner.benoit/papiers/DiceSimulation.pdf), [Jones on achievement sets](https://doi.org/10.4169/amer.math.monthly.118.06.508) and [Berstel and Boasson on limits of words](https://doi.org/10.1006/jcss.1997.1497). This draft makes no claim of priority for these connections.

## Build

Run the following from this folder in a POSIX shell with pdfLaTeX. For the layout of the checked-in PDFs, place `maa-monthly.sty` from the [MAA templates](https://maa.org/publication/the-american-mathematical-monthly/) beside `main.tex`. The stylesheet is distributed separately by the MAA. The source also supports a standard article layout when it is absent. Pagination will differ.

```sh
set -e
for pass in 1 2
do
    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error -jobname=anonymous '\def\Blind{1}\input{main.tex}'
    pdflatex -halt-on-error -jobname=named '\def\Named{1}\input{main.tex}'
done
pdflatex -halt-on-error cover-letter.tex
```

Both review PDFs add a title sheet. The anonymous PDF omits the byline, author details and author metadata. The shared source contains author details. Use only the anonymous PDF for blind review.

## Before submission

- Review the proofs, references, affiliation, biography and generative AI disclosure. Check the [publisher's guidance](https://authorservices.taylorandfrancis.com/editorial-policies/using-ai-in-your-research-and-manuscript-preparations/) and the journal's submission instructions.
- Add the author's confirmed funding, contributions and conflict-of-interest statements to a local `declarations.tex`. Only the named build reads that file. The current PDF does not assert unconfirmed declarations.
- The [cover letter](cover-letter.tex) reads an optional `letter-confirmations.tex`. Supply the author's own confirmation of originality, publication and concurrent submission status, and relevant disclosures, then rebuild on the submission date. Mention the public draft as appropriate.
- Use the same abstract and keywords as the manuscript. No submission has been made as part of this draft.
