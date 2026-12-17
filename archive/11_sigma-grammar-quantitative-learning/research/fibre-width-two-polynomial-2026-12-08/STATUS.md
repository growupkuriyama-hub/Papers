# Status: width-two polynomial shortening — 完了（今回分）

Base main: ca1913c580d2b8f04f067761bdae3f993e6e652a (PR #284). Only new Paper 11 research files. No manuscript, translation, Lean or submission changes.

- **PROVED:** the level-varying width-two model has polynomially short pure representatives, including bounded mixed common arity by level. Adjacent left-bad pairs force right returns, giving only one logarithmic factor.
- **PROVED:** a width-three layered family defeats both extreme fixed-window return counts, but does have polynomial shortening via a nonextreme phase route and commuting mixed bridges when switches are at least three levels apart.
- **CHECKED-FINITE:** 16,384 local windows; 10,000 full width-two schedules (4,999 mixed radix); 308 width-three band configurations at all subroots; 12,000 bridge inventories and 39,224 divisibilities. Two runs agree.
- **OPEN:** unrestricted width three, unequal within-level arity for width two, arbitrary CFGs over the nonrectangular nine-element monoid, and native branching of trees.
- **Resume:** see REPORT.md and LAYERED_BRIDGES.md. Try replacing the explicit layered rule pattern with a structural lemma forcing either many extreme returns or a packable route with short mixed bridges. Do not assume the width-three extreme geometry is linear; its explicit counterexample is recorded.
