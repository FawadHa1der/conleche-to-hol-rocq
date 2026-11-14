#!/usr/bin/env python3
"""Compare source identifier predicates and character-list name display."""
import json
import re
from pathlib import Path
from check_utf8_library_boundary import PINS
from check_display_boundary import ROOT, NAME_SHA, CHAR_SHA, sha, compact, body, rocq

META_PINS = {
    "leanprover/lean4:v4.35.0":"0eaca72186f0ffbabf06707769c041319916d28f557185d865077bfb063fd74d",
    "leanprover/lean4:nightly-2026-10-20":"a7ce90ba918dac836302f761e2d3a21677523a6a87739e34200ccb6cafdccb50",
}


def computational(text, name):
    m = re.search(r"^(?:@\[[^\n]*\] )?def " + name + r"\b.*?:=(.*?)(?=\n\n)", text, re.M | re.S)
    assert m, name
    return re.sub(r"--[^\n]*", "", m.group(1)).strip()


def normalize(expression):
    s = expression
    s = s.replace("c.isAlphanum", "(A || D)").replace("c.isAlpha", "A").replace("c.isDigit", "D")
    for old, new in [("isLetterLike c","L"),("isSubScriptAlnum c","S"),("letterLike c","L"),("subscript c","S"),("alpha c","A"),("digit c","D")]:
        s = s.replace(old,new)
    for char in ["A","Z","a","z","0","9","_","!","?"]:
        s = s.replace("'"+char+"'.val",str(ord(char))).replace("'"+char+"'",str(ord(char)))
    s = s.replace("'\\''","39").replace("Z.of_nat c","v").replace("c.val","v")
    s = re.sub(r"\bc\b","v",s)
    s = re.sub(r"0x[0-9A-Fa-f]+",lambda m:str(int(m.group(),16)),s)
    s = s.replace("%Z","").replace("∧","&&").replace("≤","<=").replace("≥",">=").replace("≠","!=")
    s = s.replace("<=?","<=").replace("=?","==")
    return s


def predicate(expression):
    tokens = re.findall(r"&&|\|\||<=|>=|==|!=|=|negb|[()]|\d+|[vADLS]", normalize(expression))
    # Fail if a translation left an unrecognized token.
    assert "".join(tokens) == re.sub(r"\s+","",normalize(expression)), expression
    pos = 0
    precedence = {"||":1,"&&":2,"<=":3,">=":3,"==":3,"!=":3,"=":3}
    def expr(level=0):
        nonlocal pos
        token=tokens[pos];pos+=1
        if token=="(":
            left=expr();assert tokens[pos]==")";pos+=1
        elif token=="negb":left=("not",expr(4))
        else:left=int(token)if token.isdigit()else token
        while pos<len(tokens)and tokens[pos]in precedence and precedence[tokens[pos]]>=level:
            op=tokens[pos];pos+=1;right=expr(precedence[op]+1)
            if op==">=":left=("<=",right,left)
            elif op=="!=":left=("not",("==",left,right))
            elif op=="=":left=("==",left,right)
            elif op in ["&&","||"]:
                l=list(left[1:])if isinstance(left,tuple)and left[0]==op else[left]
                r=list(right[1:])if isinstance(right,tuple)and right[0]==op else[right]
                left=tuple([op]+l+r)
            else:left=(op,left,right)
        return left
    result=expr();assert pos==len(tokens);return result


def main():
    model=(ROOT/"rocq/DisplayIdentifier.v").read_text()
    names=(ROOT/"rocq/DisplayName.v").read_text()
    p=ROOT.parent/"upstream-con-leche/ConLeche/Kernel/Name.lean";assert sha(p)==NAME_SHA
    source=p.read_text();versions={}
    for pin,cfg in PINS.items():
        assert(ROOT.parent/cfg["upstream"]/"lean-toolchain").read_text().strip()==pin
        lib=Path.home()/".elan/toolchains"/cfg["directory"]/"src/lean"
        meta=lib/"Init/Meta/Defs.lean";char=lib/"Init/Data/Char/Basic.lean"
        assert sha(meta)==META_PINS[pin]and sha(char)==CHAR_SHA
        mt=meta.read_text();ct=char.read_text()
        alpha=computational(ct,"isAlpha").replace("c.isUpper","("+computational(ct,"isUpper")+")").replace("c.isLower","("+computational(ct,"isLower")+")")
        subs=computational(mt,"isSubScriptAlnum").replace("isNumericSubscript c","("+computational(mt,"isNumericSubscript")+")")
        mapping={"alpha":alpha,"digit":computational(ct,"isDigit"),"letterLike":computational(mt,"isLetterLike"),"subscript":subs,"first":computational(mt,"isIdFirst"),"rest":computational(mt,"isIdRest")}
        for name,expected in mapping.items():
            actual=rocq(model,name).split(":=",1)[1]
            if "let v:="in actual:actual=actual.split(" in",1)[1]
            assert predicate(actual)==predicate(expected),(pin,name)
        versions[pin]={"meta_sha256":META_PINS[pin],"char_sha256":CHAR_SHA,"predicates":list(mapping)}
    assert compact(body(source,"Display.idShaped"))==compact('''def Display.idShaped (s : String) : Bool :=
  match s.toList with | [] => false | c :: cs => Lean.isIdFirst c && cs.all Lean.isIdRest''')
    assert compact(rocq(model,"idShaped"))==compact(" s:=match s with[]=>false|c::cs=>first c&&forallb rest cs end")
    expected_source={
      "Display.Acc.component":'''def Display.Acc.component (a : Display.Acc) (s : String) : Display.Acc :=
  if Display.idShaped s then a.chars s
  else ((a.piece "«" 0).escaped '»' s).piece "»" 0''',
      "componentList":'''def componentList : Name → List (String ⊕ Nat) → List (String ⊕ Nat)
  | .anonymous, acc => acc | .str p s, acc => componentList p (.inl s :: acc)
  | .num p n, acc => componentList p (.inr n :: acc)''',
      "render":'''def render (n : Name) : String :=
  match n with | .anonymous => "[anonymous]" | _ =>
    let (a, _) := (componentList n []).foldl (init := ((Display.Acc.mk "" 0 0 false), true))
      fun (a, first) c =>
        let a := if first then a else a.piece "." 1
        match c with | .inl s => (a.component s, false)
        | .inr k => (a.chars (toString k), false)
    a.finish''',
    }
    for name,expected in expected_source.items():assert compact(body(source,name))==compact(expected),name
    expected_model={
      "component":" a s:=if DisplayIdentifier.idShaped s then chars a s else piece(DisplayEscape.escaped(piece a[171]0)187 s)[187]0",
      "step":""" (a:Acc*bool)(c:ScanTypes.Bytes+nat):Acc*bool:=let '(a,first):=a in let a:=if first then a else piece a[46]1 in
  match c with |inl s=>(component a(characters s),false) |inr k=>(chars a(ScanDecimalRender.digits k),false)end""",
      "body":" n:=fst(fold_left step(componentList n[])(empty,true))",
      "render":' n:=match n with |NAnon=>ScanTypes.bytes("[anonymous]"%string)|_=>finish(body n)end',
      "characters":" b:=match Scan.decodeUTF8 b with Some cs=>cs|None=>[]end",
    }
    for name,expected in expected_model.items():assert compact(rocq(names,name))==compact(expected),name
    actual=re.search(r"Fixpoint componentList(.*?)\.\n",names,re.S).group(1)
    assert compact(actual)==compact("""(n:Name)(acc:list(ScanTypes.Bytes+nat)):=match n with
  |NAnon=>acc|NStr p s=>componentList p(inl s::acc)|NNum p k=>componentList p(inr k::acc)end""")
    print(json.dumps({"status":"passed","upstream_name_sha256":NAME_SHA,"versions":versions,
      "rocq_sources":{n:sha(ROOT/n)for n in["rocq/DisplayIdentifier.v","rocq/DisplayName.v","rocq/ScanObjectInvariant.v","rocq/ScanDisplayStrings.v","rocq/ScanAllStringValidity.v","rocq/ScanFastDisplayValidity.v","rocq/ExportNameValidity.v"]},
      "endpoints":["DisplayIdentifier.shaped_safe","DisplayIdentifier.rest_separators","DisplayName.body_cap","DisplayName.characters_representation","ScanFastDisplayValidity.word64_name","ScanFastDisplayValidity.word64_safety","ScanFastDisplayValidity.word64_quotient","ExportNameValidity.parsed_bytes"],
      "scope":"Exact pinned identifier predicates compared as Boolean-expression trees, and source name component/accumulator/fold rendering transcribed on character lists. Actual complete word64 parsing derives validity of name/safety/quotient string fields, and reconstruction preserves valid name tables from the initial state. These invariants exclude the model character-decoder fallback on parsed data. Native String storage/iteration and complete threaded/CLI execution remain separate."},indent=2))


if __name__=="__main__":main()
