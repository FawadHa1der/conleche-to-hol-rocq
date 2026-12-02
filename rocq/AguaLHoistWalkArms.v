(** Small execution facts for the walk dispatch arms. Every successful
    selected arm returns, so the later cases cannot execute afterward. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaExprGraph AguaLFrontIdGet AguaLExprViewCases AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaExprGraph AguaLFrontIdGet AguaLExprViewCases AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistWalkArms.
Local Opaque U W add mul sub ld64 eqb half32b invoke.
Theorem check p k counter tail s signal final:
 step p k(Seq(walkCheck counter)tail)s=Ok(signal,final)->step p k tail s=Ok(signal,final).
Proof.
 cbn[walkCheck step evalC evalCmp evalE evalBin bind].
 destruct(ld64(heap s)(tier0 1)(add(W counter)(locals s 12)))as[size|error];cbn[bind];[|discriminate].
 destruct(U size<=?U(locals s 13));cbn[bind step evalE];[discriminate|exact(fun Run=>Run)].
Qed.
Theorem call p k name s signal final:
 step p k(walkCallArm name)s=Ok(signal,final)->branchCall p k name s signal final.
Proof.
 cbn[walkCallArm step evalArgs evalE evalBin bind].
 destruct(invoke p k name[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;sub(locals s 6)(W 1)]s)
 as[[returned last]|error]eqn:Call;cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl];[|discriminate].
 intro Run;injection Run as Signal Final;subst signal final;exists s,returned,last;split;[reflexivity|split;[intros;reflexivity|]].
 exact(conj Call(conj eq_refl eq_refl)).
Qed.
Theorem narrow p k counter name s signal final:
 step p k(walkNarrowArm counter name)s=Ok(signal,final)->branchCall p k name s signal final.
Proof. intro Run;apply call;apply(check p k counter(walkCallArm name)s signal final);exact Run. Qed.
Theorem leaf p k counter s signal final:
 step p k(walkLeaf counter)s=Ok(signal,final)->signal=Returned[locals s 5]/\final=s.
Proof.
 intro Run;apply(check p k counter(Return[Var 5])s signal final)in Run.
 cbn[step evalArgs evalE bind]in Run;injection Run as Signal Final;exact(conj(eq_sym Signal)(eq_sym Final)).
Qed.
Theorem constant p k s signal final:
 step p k walkConstArm s=Ok(signal,final)->
 branchNote p k(keyLow(readWord(heap s)(tierA 18(locals s 12))(locals s 13)))s signal final.
Proof.
 intro Run;apply(check p k 18 _ s signal final)in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(ld64(heap s)(tierA 18(locals s 12))(locals s 13))as[packed|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(invoke p k "hoist_note"[half32b false packed;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]s)
 as[[returned last]|error]eqn:Call;cbn[bind step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final;exists s,returned,last;split;[reflexivity|split;[intros;reflexivity|]].
 rewrite(front_id_ld64 _ _ _ _ Read);rewrite half_low in Call;exact(conj Call(conj eq_refl eq_refl)).
Qed.
Theorem call_frame p k name before after signal final:
 heap after=heap before->(forall i,(i<7)%nat->locals after i=locals before i)->
 branchCall p k name after signal final->branchCall p k name before signal final.
Proof.
 intros Heap Locals[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]];exists start,returned,last.
 split;[rewrite Memory;exact Heap|split;[intros i Low;rewrite(Arguments i Low);apply Locals;exact Low|]].
 rewrite(Locals 0%nat ltac:(lia)),(Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),(Locals 3%nat ltac:(lia)),(Locals 4%nat ltac:(lia)),(Locals 5%nat ltac:(lia)),(Locals 6%nat ltac:(lia))in Call.
 exact(conj Call(conj Signal Final)).
Qed.
Theorem note_frame p k key before after signal final:
 heap after=heap before->(forall i,(i<7)%nat->locals after i=locals before i)->
 branchNote p k key after signal final->branchNote p k key before signal final.
Proof.
 intros Heap Locals[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]];exists start,returned,last.
 split;[rewrite Memory;exact Heap|split;[intros i Low;rewrite(Arguments i Low);apply Locals;exact Low|]].
 rewrite(Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),(Locals 3%nat ltac:(lia)),(Locals 4%nat ltac:(lia)),(Locals 5%nat ltac:(lia))in Call.
 exact(conj Call(conj Signal Final)).
Qed.
Theorem application p k s signal final:
 step p k walkAppArm s=Ok(signal,final)->branchCall p k "hoist_app" s signal final.
Proof.
 intro Run;cbn[walkAppArm step evalE evalBin pairIndexExpr bind]in Run.
 apply narrow in Run;eapply call_frame;[| |exact Run];[reflexivity|].
 intros i Low;cbn[setLoc locals];assert(E:(i=?13)%nat=false)by(apply Nat.eqb_neq;lia);rewrite E;reflexivity.
Qed.
Definition selectedBranch node:=match node with
 |NodeBvar _=>walkLeaf 22|NodeSort _=>walkLeaf 16|NodeLit _=>walkLeaf 2
 |NodeConst _ _=>walkConstArm|NodeApp _ _=>walkAppArm
 |NodeFvar _ _=>walkNarrowArm 26 "hoist_fvar"|NodeLam _ _=>walkNarrowArm 28 "hoist_lam"
 |NodeForall _ _=>walkNarrowArm 30 "hoist_forall"|NodeLet _ _ _=>walkNarrowArm 20 "hoist_let"
 |NodeProj _ _ _=>walkNarrowArm 32 "hoist_proj" end.
Theorem returns p k node s signal final:
 step p k(selectedBranch node)s=Ok(signal,final)->exists returned,signal=Returned returned.
Proof.
 intro Run;destruct node;cbn[selectedBranch]in Run.
 all:first[apply leaf in Run|apply narrow in Run|apply application in Run|apply constant in Run].
 all:try(destruct Run as[Signal Final];eexists;exact Signal).
 all:destruct Run as[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]];eexists;exact Signal.
Qed.
End AguaLHoistWalkArms.
Print Assumptions AguaLHoistWalkArms.returns.
