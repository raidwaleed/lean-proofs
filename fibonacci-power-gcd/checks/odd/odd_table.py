# Builds the per-p table of PROOF_ODD.md section 6 from an odd_classify output file.
import re, sys
rows = {}
p = None
for line in open(sys.argv[1]):
    m = re.match(r'p = (\d+):', line)
    if m: p = int(m.group(1)); rows[p] = ([], [], []); continue
    m = re.search(r'q = (\d+)\s.*?U1: (.{20}) (.*?)\s+\[', line)
    if not m or p is None: continue
    q = int(m.group(1)); st = m.group(3)
    L, Gn, O = rows[p]
    if st.startswith('OPEN'): O.append(str(q)); continue
    if 'loss 2^' in st: L.append('2 (if 6∣k)'); continue
    mm = re.match(r'Thm [CF]: (.*) \(F\), (.*) \(L\)', st)
    if mm:
        f, l = mm.group(1), mm.group(2)
        tag = '' if f == l else (' (F only)' if f != 'no change' else ' (L only)')
        kind = f if f != 'no change' else l
        if kind.startswith('loss'): L.append(str(q) + tag)
        elif kind.startswith('gain'): Gn.append(str(q) + tag)
        continue
    mm = re.search(r'gain (\d+)\^(\d+)', st)
    if mm: Gn.append('%s^%s' % (mm.group(1), mm.group(2)) if mm.group(2) != '1' else mm.group(1))
for p, (L, Gn, O) in rows.items():
    print('| %d | %s | %s | %s |' % (p, ', '.join(L) or '—', ', '.join(Gn) or '—', ', '.join(O) or 'none'))
