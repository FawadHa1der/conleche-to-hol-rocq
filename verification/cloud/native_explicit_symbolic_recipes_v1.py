"""Pure symbolic lift of the frozen setup/trace V3 formulas.

Unknown artifacts and ToolFacts are typed expression parameters, never dummy
bytes or observed values. This module cannot validate an actual setup/trace.
The caller authenticates and loads the frozen model modules from owned buffers.
"""
from contextlib import contextmanager
from dataclasses import dataclass
import json
from unittest.mock import patch


class RecipeError(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise RecipeError(reason)


@dataclass(frozen=True)
class HashRef:
    index: int


class Pool:
    def __init__(self, workspace):
        require(type(workspace) is str and workspace,'workspace identifier')
        self.workspace = workspace
        self.hash_nodes, self.trace_nodes = [], []
        self._hash_ids, self._trace_ids = {}, {}

    def _intern(self, value, table, ids):
        key = json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
        if key not in ids:
            ids[key] = len(table)
            table.append(value)
        return ids[key]

    def expression(self, value):
        return HashRef(self._intern(value,self.hash_nodes,self._hash_ids))

    def constant(self, value):
        require(type(value) is int and 0 <= value < 2**64,'known source UInt64')
        return self.expression(dict(op='constant_UInt64',hex=f'{value:016x}'))

    def mix(self, first, second):
        require(type(first) is HashRef and type(second) is HashRef,'typed symbolic hashes')
        return self.expression(dict(op='selected_mix64',arguments=[first.index,second.index]))

    def artifact(self, path, display, owner, extension):
        require(path.startswith('/HYPOTHETICAL/'),'explicit hypothetical artifact root')
        # The canonical path is the parameter identity. Trace and output
        # descriptor uses of the same owned bytes must share this exact node;
        # their display/owner/extension roles are bound by the registry rows.
        return self.expression(dict(op='selected_file_hash',text=False,
            parameter=dict(kind='owned_artifact_bytes',workspace=self.workspace,canonical_path=path),
            actual_bytes=None,actual_hash=None))

    def tool_string(self, name):
        require(name in ['githash','target'],'selected opaque string hash parameter')
        return self.expression(dict(op='selected_pure_string',
            parameter=dict(kind='ToolFacts',workspace=self.workspace,field=name),
            actual_value=None,actual_hash=None))

    def trace(self, caption, hashed, children):
        require(type(caption) in [str,dict],'literal or symbolic caption')
        require(type(hashed) is HashRef,'typed hash expression')
        require(type(children) is tuple,'ordered owned trace children')
        return self._intern(dict(caption=caption,hash_expression=hashed.index,
            ordered_inputs=[child.identifier for child in children]),self.trace_nodes,self._trace_ids)

    def frozen(self):
        return dict(schema='native_explicit_symbolic_recipe_DAG_v1',workspace=self.workspace,
            hash_nodes=self.hash_nodes,trace_nodes=self.trace_nodes,
            actual_ToolFacts=None,actual_artifact_bytes=None,runtime_acceptance=False,
            proof_acceptance=False,full_port_complete=False)


def trace_class(pool):
    class RecipeTrace:
        def __init__(self, caption, hashed, inputs=()):
            if type(hashed) is int:
                hashed = pool.constant(hashed)
            require(type(hashed) is HashRef,'source constant or symbolic hash required')
            require(type(inputs) is tuple and all(type(t) is RecipeTrace for t in inputs),'source trace input shape')
            self.caption, self.hash, self.inputs = caption,hashed,inputs
            self.identifier = pool.trace(caption,hashed,inputs)

        def mix(self, other):
            require(type(other) is RecipeTrace,'internally derived symbolic trace')
            return RecipeTrace(self.caption,pool.mix(self.hash,other.hash),self.inputs+(other,))

        def clear(self):
            return RecipeTrace(self.caption,self.hash)

        def rename(self, caption):
            return RecipeTrace(caption,self.hash,self.inputs)

        def serialized_inputs(self):
            raise RecipeError('symbolic recipe is not runtime trace serialization')
    return RecipeTrace


@contextmanager
def lift(core, semantics, pool):
    """Preserve original derive_trace/derive_outputs bodies and lift their leaves.

    Trace.mix/clear/rename retain exactly the frozen ordered tree operations.
    Source constants keep their selected UInt64 values. Artifact hash and opaque
    getter leaves remain expressions. All original model guards still run.
    """
    Trace = trace_class(pool)

    class RecipeSemantics(semantics.Semantics):
        def _bytes(self, path):
            raise RecipeError('actual artifact bytes forbidden in source recipes')

        def _file_trace(self, key, ext):
            path = self.artifact_path(key,ext)
            display = self.artifact_display_path(key,ext)
            owner = [key[0],'.'.join(key[1])]
            return Trace(display,pool.artifact(path,display,owner,ext))

        def _file_descriptor(self, path, ext):
            require(type(path) is str and path.startswith('/HYPOTHETICAL/'),'hypothetical descriptor path')
            # The caller separately binds each descriptor path to its unique
            # source-projected registry row; this is not an allowlist matcher.
            ref = pool.artifact(path,None,None,None)
            return dict(recipe='lowercase_16_digit_hex_hash_then_exact_suffix',
                        hash_expression=ref.index,suffix='.'+ext if ext else '',canonical_path=path)

        def _lean(self):
            caption = dict(op='string_concat',parts=['Lean ',
                dict(parameter='ToolFacts.version_core',workspace=pool.workspace),', commit ',
                dict(parameter='ToolFacts.githash',workspace=pool.workspace)])
            return Trace(caption,pool.tool_string('githash'))

        def _platform(self):
            caption = dict(parameter='ToolFacts.target',workspace=pool.workspace)
            return Trace(caption,pool.tool_string('target'))

        def check_trace(self, *args, **kwargs):
            raise RecipeError('actual trace validation is outside source projection')

        def check_setup(self, *args, **kwargs):
            raise RecipeError('actual setup validation is outside source projection')

    with patch.object(core,'Trace',Trace),patch.object(semantics,'Trace',Trace):
        yield RecipeSemantics


def constant_fixture_checks(core):
    """Compare lifted ordered-tree operations against the frozen concrete Trace.

    These are finite integer-only pure fixtures, not artifact or ToolFacts data.
    """
    pool = Pool('integer_only_fixture')
    symbolic = trace_class(pool)
    actual = core.Trace
    chains = [
        lambda T:T('root',1723).mix(T('first',13)).mix(T('second',11)),
        lambda T:T('root',1723).mix(T('hidden',19).mix(T('child',23)).clear()),
        lambda T:T('before',29).mix(T('child',31)).rename('after'),
        lambda T:T('root',1723).mix(T('first',13).mix(T('nested',37))).mix(T('last',41)),
    ]
    def evaluate(ref):
        row=pool.hash_nodes[ref]
        if row['op']=='constant_UInt64':
            return int(row['hex'],16)
        require(row['op']=='selected_mix64','no runtime parameters in integer fixtures')
        return core.mix64(*(evaluate(i) for i in row['arguments']))
    def inputs(trace):
        return [[t.caption,inputs(t) if t.inputs else f'{evaluate(t.hash.index):016x}'] for t in trace.inputs]
    for chain in chains:
        concrete,lifted=chain(actual),chain(symbolic)
        require(concrete.hash==evaluate(lifted.hash.index),'lifted constant hash differs')
        require(concrete.caption==lifted.caption and concrete.serialized_inputs()==inputs(lifted),'ordered tree differs')
    rejected=0
    for action in [lambda:symbolic('x',True),lambda:symbolic('x',-1),
                   lambda:symbolic('x',2**64),lambda:symbolic('x',11).mix(actual('y',13)),
                   lambda:symbolic('x',11).serialized_inputs()]:
        try:
            action()
        except RecipeError:
            rejected+=1
        else:
            raise RecipeError('invalid symbolic fixture accepted')
    return dict(positive_integer_tree_fixtures=len(chains),negative_type_boundary_fixtures=rejected,
                artifact_or_ToolFacts_fixtures=False,runtime_acceptance=False)
