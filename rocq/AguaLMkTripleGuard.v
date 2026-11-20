(** Successful original wrapper guards derive the packed-field width bounds;
    no input-width assumption is added to the wrapper theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
 AguaLArenaPackedGuard AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLReadOnlyCallPrefix AguaLMkPackedCode AguaLMkTripleAccepted.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
 AguaLArenaPackedGuard AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLReadOnlyCallPrefix AguaLMkPackedCode AguaLMkTripleAccepted.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLMkTripleGuard.
Definition mkTripleOr kind:=match kind with TLet=>Binary BOr(Binary BOr(Var 0)(Var 1))(Var 2)|TProj=>Binary BOr(Var 0)(Var 2)end.
Definition mkTripleGuard kind:=Ite(Compare Ne(Binary BShr(mkTripleOr kind)(Const(W 32)))(Const(W 0)))(Stop(Const(W 0)))Skip.
Local Opaque U W evalBin.
Theorem triple_guard_let_bounds a b c:evalBin BShr(evalBin BOr(evalBin BOr a b)c)(W 32)=W 0->TripleFits TLet a b c.
Proof.
 intro Guard;destruct(packed_guard_bounds _ _ Guard)as[AB C].
 assert(Inner:evalBin BShr(evalBin BOr a b)(W 32)=W 0).
 { unfold evalBin at 1;change(W(Z.shiftr(U(evalBin BOr a b))32)=W 0).
 rewrite Z.shiftr_div_pow2 by lia;rewrite Z.div_small;[reflexivity|pose proof(U_range(evalBin BOr a b));change(0<=U(evalBin BOr a b)<4294967296);lia]. }
 exact(packed_guard_bounds _ _ Inner).
Qed.
Theorem mk_triple_guard_normal kind p k s r final:step p k(mkTripleGuard kind)s=Ok(r,final)->
 r=Normal /\final=s /\TripleFits kind(locals s 0)(locals s 1)(locals s 2).
Proof.
 destruct kind;unfold mkTripleGuard,mkTripleOr;cbn[step evalC evalCmp evalE bind].
 - destruct(eqb(evalBin BShr(evalBin BOr(evalBin BOr(locals s 0)(locals s 1))(locals s 2))(W 32))(W 0))eqn:Guard;
 cbn[negb step evalE];intro Run;[|discriminate].
 injection Run as Signal State;subst r final;split;[reflexivity|];split;[reflexivity|];apply triple_guard_let_bounds,eqb_spec;exact Guard.
 - destruct(eqb(evalBin BShr(evalBin BOr(locals s 0)(locals s 2))(W 32))(W 0))eqn:Guard;
 cbn[negb step evalE];intro Run;[|discriminate].
 injection Run as Signal State;subst r final;split;[reflexivity|];split;[reflexivity|];apply packed_guard_bounds,eqb_spec;exact Guard.
Qed.
Theorem mk_triple_invoke_fits kind p fuel name total rest internName keep update s a b c values final:
 lookup p name=Some(exactMkTriple total(mkTripleGuard kind::rest)internName keep update)->
 invoke p(exec p fuel)name[a;b;c]s=Ok(values,final)->TripleFits kind a b c.
Proof.
 intros Lookup Run;unfold invoke in Run;rewrite Lookup in Run;destruct fuel as[|fuel];[discriminate|].
 change((result<-step p(exec p fuel)(Seq(mkTripleGuard kind)(mkTripleBody rest internName keep update))(State(heap s)(localsInit[a;b;c]));;
 let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final))in Run.
 rewrite step_sequence in Run.
 destruct(step p(exec p fuel)(mkTripleGuard kind)(State(heap s)(localsInit[a;b;c])))as[[signal after]|error]eqn:Guard;cbn[bind]in Run;[|discriminate].
 exact(proj2(proj2(mk_triple_guard_normal kind p(exec p fuel)(State(heap s)(localsInit[a;b;c]))signal after Guard))).
Qed.
End AguaLMkTripleGuard.
Print Assumptions AguaLMkTripleGuard.mk_triple_invoke_fits.
