"""Enumerate L_n directly; braces denote the unary constructor."""
terms = {'a'}
clean = 'a'
for n in range(1, 5):
    terms = {'[' + x + y + ']' for x in terms for y in terms} | {'{' + x + '}' for x in terms}
    clean = '[' + clean + clean + ']'
    if n < 2:
        continue
    target = {w for w in terms if w.count('{') >= 2}
    suffix = '[{a}{a}]' + ']' * (n - 2)
    bad_suffix = '[{a}[aa]]' + ']' * (n - 2)
    clean_suffix = '[[aa][aa]]' + ']' * (n - 2)
    assert clean.endswith(clean_suffix)
    R = clean[:-len(clean_suffix)]
    exceptional = {w[:-len(suffix)] for w in target if w.endswith(suffix)
                   and w[:-len(suffix)] + bad_suffix not in target}
    assert exceptional == {R} and len(R) == 3 * 2**n - n - 10
    print(n, len(target), len(exceptional), len(R))
