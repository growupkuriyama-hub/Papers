# VERIFICATION (measured 2026-12-05 20:12 JST)

## Git
- Base: origin/main = ac993f8942c68b6fa0453e7b01e3bbcd0b44e1dc (unchanged; no commit to main or other branches)
- Branch: project2/llm-research-assets-round1 (new)
- Pushes: 6 successful pushes before this file (d0bf678, ab66a12, 97cc261 [prereg], 8c8d975, c414135, a1b694d) — each followed by `git ls-remote`, remote head = local HEAD.
- This VERIFICATION.md is committed in one further commit after the bundle was made; its SHA is reported in the final answer and in the ZIP listing.

## Bundle
- File: project2_llm_research_assets_round1.bundle (incremental; **prerequisite ac993f8942c68b6fa0453e7b01e3bbcd0b44e1dc**)
- Head in bundle: a1b694d388546d7a6d8bebfcb00a208172dbabf9 refs/heads/project2/llm-research-assets-round1
- SHA-256: 5328555193c38c74d68095854311c7eeab9954b8179f2c7febb2c49a77b6a81c
- `git bundle verify`: "is okay". `git bundle list-heads`: as above.
- Restore test: fresh repo + depth-1 fetch of ac993f8 + fetch from bundle → HEAD a1b694d…, tree d3456283835d72a77d0ce246349f12e22a469810, identical to the original HEAD and tree.

## Result files (SHA-256)
- ecc48ea97058107a7bdcedb927e205db9ae2d49551c2742bdfbaa68825debaab  raw/pos_gru.jsonl
- aec845940c1a4f7a140af1f1026ecc3040db9ee04f86cd345acd969303fce452  raw/pos_tf.jsonl
- 59fc84d3ad342df570ad36259ae2984425db6a256cb41b73de4ffb50ce5d22a5  raw/pos_tfw2.jsonl
- 7f73179dcad3c5d707c9cb49535f3419e84cc65da37e5279b56d1fbbd66fcf17  raw/pos_tfw2_ctrl.jsonl
- ae30a346f33d73118256c25e8417fa0bf5dccff921bb91311741acdafc6a1a0a  a0_ngram_vs_laminar.json
- efb881c0217fe62ef6821b94d36607c8dc9b8f7f3f9e68a3e155166502732461  a1_chang_coverage.json
- 693d19b7c3d8b4c60f036e03a2c3ee2bb8131963dbc18ad3bdf64435f2d4d04a  a2_interval_coverage.json
- 52b28aefa3a8b47c718c9b033b13881032751b35b018a9e21bf8838cae787038  a3_baseline_predictions.json
- 47de6667a8b2ea10b5e5a265a868cb439b1640649ee46e2b2c7c74713ede9999  pos_ahalf_exploratory.json
- f4a1ca74f1fda82d09f51877615d420c0839df4c8851523abe5cdd03166a5e81  pos_analysis.json
- 20bf0affabae5cfba21f13848d15f98d46c0ef14a95bcc7e8b097b89cf99d9d3  pos_exploratory.json
- cf84cb5a1b89d9b3f021535016ef48eb63d10611c625382126856c575ea2ce4f  pos_paircov_exploratory.json
- b7b0276cd8c98bafb3eda2f7b504eb84b256638a547185d045cf58a094e10492  a4_witness_paths.txt
- 0c3d59b07183791dd77c627a823352f8ac8f0afd6d3bd0c9ad9687d347f0db93  pos_ahalf_stdout.txt
- bcc1c353c005b02ba89e02848bb89fb03d85fc7e125c615dddd6fb2bdcb88c10  pos_analysis_stdout.txt
- eff3a4facb86d74004cde75c464dd7813ce2f52f6698840fa4ade2aad4e3a00b  pos_exploratory_stdout.txt
- 86b2bcaeed7cb654bcf64bd6a7ef258348565141e622833df96a6e60b7ac96cb  pos_paircov_stdout.txt

## Experiments re-run status
- Non-neural scripts: a0 and a4 re-run after their last code edit (a0 JSON SHA-256 unchanged; a4 text output byte-identical); a1, a2, a3 were run once after their last edit.
- POS experiment: run once (2160 runs). Not re-run a second time; PyTorch CPU results may differ in low-order digits across machines.
- FUNC: pilot only (`pilot/func_pilot.jsonl`).

## Not available / not done
- Tang et al. (PLOS ONE) full text; Pruthi et al. code (license not confirmed, not downloaded); full PDFs of Chang/Yang beyond extraction limit; Zhang & Li and Chen full texts.
- No model weights, external corpora, or PDFs stored.

## Project storage
- Attempted to save the FULL report to the claude.ai Project at `claude/project2-llm-research-assets/`; refused because the Project is at its maximum size. Nothing was deleted. Local and GitHub copies only.

## ZIP
- project2_llm_research_assets_round1_all.zip SHA-256 17ee5421dcf8391d81d7f494877b2b00f4021f189e55778908ed71a1317bb29e; `unzip -t`: no errors. Contents: round1/ (at commit 48f5d8f), FULL, README, VERIFICATION (as of 48f5d8f), bundle, ZIP_MANIFEST.txt.
