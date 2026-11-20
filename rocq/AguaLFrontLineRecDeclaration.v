(** The emitted declaration branch validates exactly the selected declaration
    and retains the actual line_rec state, including its unchanged data fields. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecDeclaration.
Definition lineDeclNames:=["scan_axiom";"scan_def";"scan_thm";"scan_opaque";"scan_quot";"scan_ind_decl"].
Definition lineDeclName key:=if eqb key(W 4)then "scan_axiom"else if eqb key(W 12)then "scan_def"else
 if eqb key(W 60)then "scan_thm"else if eqb key(W 45)then "scan_opaque"else
 if eqb key(W 49)then "scan_quot"else "scan_ind_decl".
Definition LineDeclCalls p call value m:=forall name s start,In name lineDeclNames->heap s=m->
 invoke p call name[start]s=Ok([value name m start],s).
Definition lineRecDeclModel value s:=
 if negb(eqb(locals s 3%nat)(W 0))then(Returned lineRecError,s)else
 let ready:=setLoc s 13(value(lineDeclName(locals s 11%nat))(heap s)(locals s 12%nat))in
 if eqb(locals ready 13%nat)(W 0)then(Returned lineRecError,ready)else
 if U(locals ready 13%nat)<=?U(locals ready 10%nat)then(Returned lineRecError,ready)else
 (Normal,setLoc ready 3(W 4)).
Local Opaque word byte U W eqb.
Theorem line_rec_decl p call value s:LineDeclCalls p call value(heap s)->
 step p call lineRecDecl s=Ok(lineRecDeclModel value s).
Proof.
 intro Calls;unfold lineRecDecl,lineRecDeclModel,lineDeclName;
 cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 3%nat)(W 0)));cbn[bind];[reflexivity|].
 destruct(eqb(locals s 11%nat)(W 4));cbn[bind step evalArgs evalE evalC evalCmp];
 try destruct(eqb(locals s 11%nat)(W 12));cbn[bind step evalArgs evalE evalC evalCmp];
 try destruct(eqb(locals s 11%nat)(W 60));cbn[bind step evalArgs evalE evalC evalCmp];
 try destruct(eqb(locals s 11%nat)(W 45));cbn[bind step evalArgs evalE evalC evalCmp];
 try destruct(eqb(locals s 11%nat)(W 49));cbn[bind step evalArgs evalE evalC evalCmp];
 match goal with |-context[invoke p call ?name [?start]s]=>
 rewrite(Calls name s start)by(first[reflexivity|unfold lineDeclNames;cbn;tauto])end;
 cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl].
 all:match goal with |-context[if eqb ?ending(W 0)then _ else _]=>
 destruct(eqb ending(W 0));cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|]end.
 all:match goal with |-context[U ?ending<=?U ?position]=>
 destruct(U ending<=?U position);reflexivity end.
Qed.
End AguaLFrontLineRecDeclaration.
Print Assumptions AguaLFrontLineRecDeclaration.line_rec_decl.
