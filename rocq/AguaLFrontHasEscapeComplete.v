(** The exact has_escape clamp and interval guard establish a valid scan
    for every word pair, including endpoints beyond the physical input. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHasEscapeComplete.
Definition hasEscapeTail classes:=
 Seq(Ite(Compare Ule(Var 1)(Var 0))(Return[Const(W 0)])Skip)
 (Seq(Scan8 0(ArrBytes 243)(Var 0)(Var 1)classes)
 (Seq(Ite(Compare Ult(Var 0)(Var 1))(Return[Const(W 1)])Skip)(Return[Const(W 0)]))).
Local Opaque word byte U W add sub scanN len8.
Lemma has_escape_tail_complete p k classes s:
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p k(hasEscapeTail classes)s=Ok(q,t).
Proof.
 intro Size;unfold hasEscapeTail;cbn[step evalC evalE evalCmp evalArgs bind src8].
 destruct(U(locals s 1%nat)<=?U(locals s 0%nat))eqn:Done;cbn[step evalE evalArgs bind];[eauto|].
 apply Z.leb_gt in Done.
 assert(Before:(U(locals s 0%nat)<=?U(locals s 1%nat))=true)by(apply Z.leb_le;lia).
 assert(Within:(U(locals s 1%nat)<=?Z.of_nat(List.length(bytes(heap s)243)))=true)by(apply Z.leb_le;exact Size).
 rewrite Before,Within;cbn[andb bind step evalC evalE evalCmp setLoc locals heap Nat.eqb].
 destruct(U(W(scanN(bytes(heap s)243)classes(U(locals s 0%nat))(U(locals s 1%nat))))<?U(locals s 1%nat));
 cbn[step evalArgs evalE bind];eauto.
Qed.
Theorem has_escape_body_complete p k classes s:exists q t,step p k(hasEscapeBody classes)s=Ok(q,t).
Proof.
 change(exists q t,step p k(Seq(Ite(Compare Ult(Len8 243)(Var 1))(Assign 1(Len8 243))Skip)(hasEscapeTail classes))s=Ok(q,t)).
 cbn[step evalC evalE evalCmp bind];destruct(U(len8(heap s)243)<?U(locals s 1%nat))eqn:Clamp;
 cbn[step evalE bind];apply has_escape_tail_complete;cbn[setLoc locals heap Nat.eqb].
 - apply len8_no_larger.
 - apply Z.ltb_ge in Clamp;pose proof(len8_no_larger(heap s)243);lia.
Qed.
Theorem has_escape_complete p fuel classes name s index ending:
 lookup p name=Some(exactHasEscape classes) ->
 invoke p(exec p(Datatypes.S fuel))name[index;ending]s=Ok([hasEscapeValue(heap s)classes index ending],s).
Proof.
 intro Lookup;destruct(has_escape_body_complete p(exec p fuel)classes(State(heap s)(localsInit[index;ending])))as[q[t Run]].
 destruct(has_escape_body p(exec p fuel)classes(State(heap s)(localsInit[index;ending]))q t Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p fuel)(hasEscapeBody classes)(State(heap s)(localsInit[index;ending])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([hasEscapeValue(heap s)classes index ending],s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontHasEscapeComplete.
Print Assumptions AguaLFrontHasEscapeComplete.has_escape_complete.
