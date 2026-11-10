#!/usr/bin/env python3
"""Embed the pinned Lean export as concrete Rocq L/table definitions.

This is an untrusted syntax generator, not a refinement certificate. Generated
WF/layout/minimum checks are kernel computations. A generated program must also
be linked to the pinned source and its compiled directives compared against the
independently parsed checker.s before it supports an artifact claim.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

sys.setrecursionlimit(100000)
HEADER = '''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From ConLeche Require Import X64Words X64 X64CompilerBin AguaL AguaLFunctionTrees AguaLTable AguaLMinimumTableCheck.
Import ListNotations X64Words AguaLFunctionTrees AguaLTable AguaLMinimumTableCheck.
Open Scope string_scope.
'''

def string(s):
    s.encode('ascii')
    return '"' + s.replace('"', '""') + '"'

def nat(s):
    if not re.fullmatch(r'[0-9]+', str(s)):
        raise ValueError(f'not a natural number: {s!r}')
    return f'{int(s)}%nat'

def tree(text):
    stack = [[]]
    for token in re.findall(r'\(|\)|[^\s()]+', text):
        if token == '(':
            stack.append([])
        elif token == ')':
            if len(stack) == 1:
                raise ValueError('unbalanced closing parenthesis')
            part = stack.pop()
            stack[-1].append(part)
        else:
            stack[-1].append(token)
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError('unbalanced or multiple forms')
    return stack[0][0]

class Encoder:
    def __init__(self, prefix, data):
        self.prefix, self.data = prefix, data
    def blob(self, token):
        key = int(token)
        if key not in self.data:
            raise ValueError(f'undefined constant data {key}')
        return f'{self.prefix}Data{key:04d}'
    def form(self, node, head, size):
        if not isinstance(node, list) or node[0] != head or len(node) != size:
            raise ValueError(f'malformed {head}: {node!r}')
        return node[1:]
    def expr(self, node):
        if not isinstance(node, list) or not node:
            raise ValueError(f'not an expression: {node!r}')
        h = node[0]
        e, n = self.expr, nat
        if h == 'c':
            (v,) = self.form(node,h,2)
            n(v)
            if int(v) >= 2**64: raise ValueError('word outside 64 bits')
            return f'(AguaL.Const (W {int(v)}%Z))'
        if h in ('v','n8','n64','g'):
            (v,) = self.form(node,h,2)
            return f'(AguaL.{dict(v="Var",n8="Len8",n64="Len64",g="Glob")[h]} {n(v)})'
        if h in ('b','w'):
            op,a,b = self.form(node,h,4)
            if h == 'b':
                ops = dict(add='BAdd',sub='BSub',mul='BMul',**{'and':'BAnd','or':'BOr','xor':'BXor','shl':'BShl','shr':'BShr','mulhi':'BMulHi'})
                return f'(AguaL.Binary X64CompilerBin.{ops[op]} {e(a)} {e(b)})'
            ops = dict(eq='Eq',ne='Ne',ult='Ult',ule='Ule',slt='Slt',sle='Sle')
            return f'(AguaL.CmpW AguaL.{ops[op]} {e(a)} {e(b)})'
        if h in ('l8','l64','n64t'):
            a,i = self.form(node,h,3)
            return f'(AguaL.{dict(l8="Ld8",l64="Ld64",n64t="Len64T")[h]} {n(a)} {e(i)})'
        if h == 'ldc':
            a,i = self.form(node,h,3)
            return f'(AguaL.Ldc {self.blob(a)} {e(i)})'
        if h in ('l64t','l32t'):
            a,t,i = self.form(node,h,4)
            return f'(AguaL.{dict(l64t="Ld64T",l32t="Ld32T")[h]} {n(a)} {e(t)} {e(i)})'
        if h == 'l32h':
            a,t,i,hi = self.form(node,h,5)
            if hi not in ('0','1'): raise ValueError('nonboolean high-half selector')
            return f'(AguaL.Ld32H {n(a)} {e(t)} {e(i)} {dict({"0":"false","1":"true"})[hi]})'
        if h == 'l8x8':
            a,i = self.form(node,h,3)
            return f'(AguaL.Ld8x8 {self.bsrc(a)} {e(i)})'
        raise ValueError(f'unknown expression: {h}')
    def bsrc(self, node):
        h = node[0]
        (a,) = self.form(node,h,2)
        if h == 'ba': return f'(AguaL.ArrBytes {nat(a)})'
        if h == 'br': return f'(AguaL.RomBytes {self.blob(a)})'
        raise ValueError(f'unknown byte source: {h}')
    def warr(self, node):
        h = node[0]
        if h == 'wp':
            (a,) = self.form(node,h,2)
            return f'(AguaL.Plain {nat(a)})'
        if h == 'wt':
            a,t = self.form(node,h,3)
            return f'(AguaL.Tier {nat(a)} {self.expr(t)})'
        raise ValueError(f'unknown word array: {h}')
    def cond(self, node):
        h = node[0]
        if h == 'cmp':
            op,a,b = self.form(node,h,4)
            ops = dict(eq='Eq',ne='Ne',ult='Ult',ule='Ule',slt='Slt',sle='Sle')
            return f'(AguaL.Compare AguaL.{ops[op]} {self.expr(a)} {self.expr(b)})'
        if h in ('and','or'):
            a,b = self.form(node,h,3)
            return f'(AguaL.{dict({"and":"CAnd","or":"COr"})[h]} {self.cond(a)} {self.cond(b)})'
        if h == 'not':
            (a,) = self.form(node,h,2)
            return f'(AguaL.CNot {self.cond(a)})'
        raise ValueError(f'unknown condition: {h}')
    def stmt(self, node):
        if isinstance(node,str):
            return dict(skip='AguaL.Skip',brk='AguaL.Break',abort='(AguaL.Stop (AguaL.Const (W 0%Z)))')[node]
        h = node[0]
        e,s,n = self.expr,self.stmt,nat
        if h in ('set','gset'):
            a,b = self.form(node,h,3)
            return f'(AguaL.{dict(set="Assign",gset="GSet")[h]} {n(a)} {e(b)})'
        if h in ('s8','s64'):
            a,i,v = self.form(node,h,4)
            return f'(AguaL.{dict(s8="St8",s64="St64")[h]} {n(a)} {e(i)} {e(v)})'
        if h in ('s64t','s32t'):
            a,t,i,v = self.form(node,h,5)
            return f'(AguaL.{dict(s64t="St64T",s32t="St32T")[h]} {n(a)} {e(t)} {e(i)} {e(v)})'
        if h == 'seq':
            a,b = self.form(node,h,3)
            return f'(AguaL.Seq {s(a)} {s(b)})'
        if h == 'if':
            c,a,b = self.form(node,h,4)
            return f'(AguaL.Ite {self.cond(c)} {s(a)} {s(b)})'
        if h == 'while':
            c,a = self.form(node,h,3)
            return f'(AguaL.While {self.cond(c)} {s(a)})'
        if h == 'abort':
            (a,) = self.form(node,h,2)
            return f'(AguaL.Stop {e(a)})'
        if h == 'ret': return '(AguaL.Return ['+';'.join(map(e,node[1:]))+'])'
        if h == 'call':
            xs,f,es = self.form(node,h,4)
            if not isinstance(xs,list) or not isinstance(es,list): raise ValueError('malformed call lists')
            return f'(AguaL.Call [{";".join(map(n,xs))}] {string(f)} [{";".join(map(e,es))}])'
        if h in ('cp64','cp8w'):
            da,di,sa,si,count = self.form(node,h,6)
            src = self.warr(sa) if h == 'cp64' else self.bsrc(sa)
            return f'(AguaL.{dict(cp64="Copy64",cp8w="Copy8W")[h]} {self.warr(da)} {e(di)} {src} {e(si)} {e(count)})'
        if h == 'scan':
            x,src,i,end,classes = self.form(node,h,6)
            return f'(AguaL.Scan8 {n(x)} {self.bsrc(src)} {e(i)} {e(end)} {self.blob(classes)})'
        raise ValueError(f'unknown statement: {h}')

def read_program(path):
    data, functions = {}, []
    for line in path.read_text().splitlines():
        if line.startswith('data '):
            _,key,hexdata = line.split(' ',2)
            if int(key) in data: raise ValueError('duplicate data key')
            data[int(key)] = bytes.fromhex(hexdata)
        elif line.startswith('fn '):
            _,name,np,nl,body = line.split(' ',4)
            functions.append((name,nat(np),nat(nl),tree(body)))
        elif line: raise ValueError(f'unknown line: {line[:80]}')
    if len({f[0] for f in functions}) != len(functions): raise ValueError('duplicate function name')
    return data,functions

def bytes_literal(data):
    return '['+';'.join(f'B {b}%Z' for b in data)+']'

def emit_program(path,out,prefix,per_module):
    data,functions = read_program(path)
    encoder = Encoder(prefix,data)
    module = prefix+'Data'
    modules=[module]
    text=[HEADER]
    for key,value in data.items(): text.append(f'Definition {prefix}Data{key:04d} : list byte := {bytes_literal(value)}.\n')
    (out/(module+'.v')).write_text(''.join(text))
    chunks=[]
    for start in range(0,len(functions),per_module):
        module=f'{prefix}Part{start//per_module:03d}';modules.append(module)
        text=[HEADER,f'From ConLeche Require Import {prefix}Data.\n']
        names=[]
        for index,(name,np,nl,body) in enumerate(functions[start:start+per_module],start):
            ident=f'{prefix}Fn{index:04d}'
            text.append(f'Definition {ident} : AguaL.fundecl := AguaL.FunDecl {np} {nl}\n  {encoder.stmt(body)}.\n')
            names.append(f'({string(name)},{ident})')
        chunk=f'{prefix}Chunk{start//per_module:03d}';chunks.append(chunk)
        text.append(f'Definition {chunk} : AguaL.program := [{";".join(names)}].\n')
        (out/(module+'.v')).write_text(''.join(text))
    module=prefix+'Program'
    text=HEADER+'From ConLeche Require Import '+' '.join(modules)+'.\n'
    text+=f'Definition {prefix}Program : AguaL.program := ('+(' ++ '.join(chunks))+')%list.\n'
    text+=f'Lemma {prefix}Program_length : List.length {prefix}Program={len(functions)}%nat.\nProof. vm_compute; reflexivity. Qed.\n'
    (out/(module+'.v')).write_text(text);modules.append(module)
    return {'modules':modules,'functions':len(functions),'data_strings':len(data),'chunks':chunks}

def tree_literal(t):
    if t is None: return 'TLeaf'
    l,k,v,r=t
    return f'(TNode {tree_literal(l)} {int(k)}%N {nat(v)} {tree_literal(r)})'

def emit_table(path,out):
    t=json.loads(path.read_text());rom=bytes.fromhex(t['rom'])
    if len(rom)!=t['romLen']: raise ValueError('incorrect ROM length')
    arrays='['+';'.join(f'AguaL.Tiered {nat(a)} {str(hi).lower()}' for a,hi in t['arrAt'])+']'
    mins='['+';'.join(f'({a}%N,{nat(n)})' for a,n in t['mins'])+']'
    tbl='None' if t['tbl'] is None else f'Some ({nat(t["tbl"][0])},{nat(t["tbl"][1])})'
    text=HEADER+f'''Definition checkerArrays : list AguaL.tiered := {arrays}.
Definition checkerLayoutMap : ntree := {tree_literal(t['lmap'])}.
Definition checkerRom : list byte := {bytes_literal(rom)}.
Lemma checker_layout_valid : layoutCheck {nat(t['nb'])} {nat(t['nw'])} checkerArrays checkerLayoutMap=true.
Proof. vm_compute; reflexivity. Qed.
Definition checkerTable : descriptorTable := {{|
  nb:={nat(t['nb'])}; nw:={nat(t['nw'])}; arrAt:=checkerArrays; lmap:=checkerLayoutMap; layOk:=checker_layout_valid;
  rom:=checkerRom; nres:={nat(t['nres'])}; ng:={nat(t['ng'])}; mins:={mins}; tbl:={tbl};
  romLen:={nat(t['romLen'])}; romLen_eq:=eq_refl |}}.
Lemma checker_minimum_valid : minimumTableCheck checkerTable=true.
Proof. vm_compute; reflexivity. Qed.
Print Assumptions checker_minimum_valid.
'''
    (out/'AguaCheckerTable.v').write_text(text)
    return ['AguaCheckerTable']

def emit_compiler_trees(export,out):
    nr=tree_literal(json.loads((export/'checker-results-tree.json').read_text()))
    sk=tree_literal(json.loads((export/'checker-stack-tree.json').read_text()))
    text=HEADER+'From ConLeche Require Import AguaCheckerInlinedProgram.\n'
    text+=f'Definition checkerResultsTree : ntree := {nr}.\n'
    text+=f'Definition checkerStackTree : ntree := {sk}.\n'
    text+='Lemma checker_results_tree : resultsTable AguaCheckerInlinedProgram=checkerResultsTree.\nProof. vm_compute; reflexivity. Qed.\n'
    text+='Lemma checker_stack_tree : stackTable "check" AguaCheckerInlinedProgram=checkerStackTree.\nProof. vm_compute; reflexivity. Qed.\n'
    text+='Print Assumptions checker_stack_tree.\n'
    (out/'AguaCheckerCompilerTrees.v').write_text(text)
    return ['AguaCheckerCompilerTrees']

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('export',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--functions-per-module',type=int,default=32)
    a=ap.parse_args()
    if a.functions_per_module<1:ap.error('positive module size required')
    a.output.mkdir(parents=True,exist_ok=True)
    manifest={'boundary':'Untrusted data embedding; semantic source and checker.s compiler linkage remain separate obligations.','sources':{}}
    for p in sorted(a.export.iterdir()):
        if p.is_file():manifest['sources'][p.name]=hashlib.sha256(p.read_bytes()).hexdigest()
    manifest['table_modules']=emit_table(a.export/'checker-table.json',a.output)
    manifest['source']=emit_program(a.export/'checker.prog',a.output,'AguaCheckerSource',a.functions_per_module)
    manifest['inlined']=emit_program(a.export/'checker-inlined.prog',a.output,'AguaCheckerInlined',a.functions_per_module)
    manifest['compiler_tree_modules']=emit_compiler_trees(a.export,a.output)
    manifest['generated']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(a.output.glob('*.v'))}
    (a.output/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({k:manifest[k] for k in ('boundary','sources')}))

if __name__=='__main__':main()
