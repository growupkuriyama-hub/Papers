# Can a Pencil Flip a Coin?

**Takayuki Kuriyama · Version 2 · 26 December 2026**  
Draft Note for *The American Mathematical Monthly*. Pending author review.

[Read the note](main.pdf) · [LaTeX source](main.tex) · [Anonymous PDF](anonymous.pdf) · [Author PDF](named.pdf) · [Cover letter draft](cover-letter.pdf)

A triangular pencil can give a fair coin in an average of 3/2 rolls. The familiar rule fails to stop on the ternary expansion of 1/2. What changes if the only exception is the expansion of √2 − 1?

## Inside the note

1. **The pencil.** Every fair rule has an exception. A three-row table puts a single exception wherever we choose.
2. **The stopping words.** Erase the labels while keeping the decision of when to stop on every input. With probability-one termination, the attainable biases form a finite ternary grid for bounded lengths and the entire unit interval for unbounded lengths.
3. **The exceptions.** The possible exception sets are precisely the nonempty closed null sets in the space of digit sequences. The first prefix that rules out the set gives a simultaneous optimum on every input. An example with uncountably many irrational exceptions has mean cost arbitrarily close to 3/2.
4. **The grammar.** If the stopping language is context-free, rational exceptions are dense among all exceptions. Theorem 4, the main result, says that for optimal rules regularity, context-freeness and rationality of the unique exception are equivalent. This statement concerns the unlabelled stopping words. In a final example, no context-free grammar generates the strings on which the rule stops now, but one generates the strings on which it has stopped by now.

## Changes in version 2

- The equivalence for optimal rules is now Theorem 4, announced early and in the abstract. Theorem 3 assumes only that the rule stops with probability one.
- The note says where Kakeya's criterion and the theorem of Berstel and Boasson already imply parts of the results. References to Knuth and Yao and to Berstel (1986) were added.
- The final example is new. The Cantor set and cost paragraphs are shorter.
- The generative AI declaration names each tool, its uses and the reason for use.

The exposition connects [Kloeckner on dice simulation](https://perso.math.u-pem.fr/kloeckner.benoit/papiers/DiceSimulation.pdf), [Jones on achievement sets](https://doi.org/10.4169/amer.math.monthly.118.06.508), [Knuth and Yao](https://www.prismmodelchecker.org/bibitem.php?key=KY76) on optimal simulation, [Berstel on complements of prefix sets](https://doi.org/10.1016/0020-0190(86)90034-7) and [Berstel and Boasson on limits of words](https://doi.org/10.1006/jcss.1997.1497). This draft makes no claim of priority for these connections.

## Build

Run the following from this folder in a POSIX shell with pdfLaTeX. The checked-in PDFs of version 2 use the built-in approximation of the Monthly layout. For the official layout, place `maa-monthly.sty` from the [MAA templates](https://maa.org/publication/the-american-mathematical-monthly/) beside `main.tex`. The stylesheet is distributed separately by the MAA. Pagination will differ.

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
- Check Theorem 3.2 of Berstel and Boasson and the statement attributed to Berstel (1986) against the original papers.
- After that review, uncomment `\def\AuthorConfirmed{}` near the top of `main.tex`. This adds the author's confirmation of review and responsibility to the AI declaration. Edit the declaration if it does not match the actual use, including the tool versions.
- Rebuild with `maa-monthly.sty`.
- Add the author's confirmed funding, contributions and conflict-of-interest statements to a local `declarations.tex`. Only the named build reads that file. The current PDF does not assert unconfirmed declarations.
- The [cover letter](cover-letter.tex) reads an optional `letter-confirmations.tex`. Supply the author's own confirmation of originality, publication and concurrent submission status, and relevant disclosures, then rebuild on the submission date. Mention the public draft as appropriate.
- Use the same abstract and keywords as the manuscript. No submission has been made as part of this draft.
