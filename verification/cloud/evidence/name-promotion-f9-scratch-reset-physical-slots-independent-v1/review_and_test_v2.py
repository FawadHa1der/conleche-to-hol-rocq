"""Keep successful V1 history; remove its nonfatal Python lexical warning."""
from pathlib import Path
import ast
import hashlib
import warnings

source = Path(__file__).with_name('review_and_test.py')
raw = source.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '4ccda5ebbd7f765a6b3d6990f59723ed1cdfa6aa23fcaf6bbbf934a6c05f1d2f'
text = raw.decode()
assert text.count('==0for') == 1
clean = text.replace('==0for', '==0 for')
with warnings.catch_warnings():
    warnings.simplefilter('ignore', SyntaxWarning)
    assert ast.dump(ast.parse(text), include_attributes=False) == ast.dump(ast.parse(clean), include_attributes=False)
for old in ['source-check-results.json','source-anchors.json','author-fixture-reproduction.json',
            'independent-model-results.json','retained-input-pins.json']:
    assert clean.count(old) == 1
    clean = clean.replace(old,old[:-5]+'-v2.json')
exec(compile(clean,str(source),'exec',dont_inherit=True,optimize=0),
     {'__name__':'independent_warning_free_source_review','__file__':str(source)})
