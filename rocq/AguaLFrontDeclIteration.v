(** Exact real declaration iteration, composing the five-result member call,
    both closing guards, field dispatch and the next cursor update. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead
 AguaLFrontDeclClose AguaLFrontDeclFields AguaLFrontMemberTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead
 AguaLFrontDeclClose AguaLFrontDeclFields AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclIteration.
Definition declNext s:=setLoc(setLoc s 0(locals s 7%nat))1(W 0).
Definition declContinueModel read fields s:=
 let '(signal,last):=declFieldsModel read fields s in
 match signal with Normal=>(Normal,declNext last)|_=>(signal,last)end.
Definition declAfterModel read fields required s:=
 if eqb(locals s 3%nat)(W 0)then(Returned[W 0],s)else
 if eqb(locals s 3%nat)(W 1)then(Returned[declCloseValue required s],s)else
 declContinueModel read fields s.
Definition declMemberState s:=setLocs s[3%nat;4%nat;1%nat;5%nat;6%nat]
 (nextMemberValue(heap s)(locals s 0%nat)(locals s 1%nat)).
Definition declIterationModel read fields required s:=declAfterModel read fields required(declMemberState s).
Local Opaque word byte U W B UB add eqb evalBin declCloseValue declFieldsModel nextMemberValue.
Theorem decl_continue p call read fields s:
 DeclReads p call fields read s->step p call(declContinue fields)s=Ok(declContinueModel read fields s).
Proof.
 intro Reads;unfold declContinue,declContinueModel;cbn[step];rewrite(decl_fields p call read fields s Reads).
 destruct(declFieldsModel read fields s)as[q t];destruct q;
 cbn[bind step evalE setLoc locals Nat.eqb];reflexivity.
Qed.
Theorem decl_after p call read fields required s:
 DeclReads p call fields read s->step p call(declAfter fields required)s=Ok(declAfterModel read fields required s).
Proof.
 intro Reads;unfold declAfter,declAfterModel;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 3%nat)(W 0));cbn[bind];[rewrite decl_fail;reflexivity|].
 cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 3%nat)(W 1));cbn[bind].
 - rewrite decl_close;reflexivity.
 - apply decl_continue;exact Reads.
Qed.
Theorem decl_iteration p call memberName read fields required s:
 invoke p call memberName[locals s 0%nat;locals s 1%nat]s=
 Ok(nextMemberValue(heap s)(locals s 0%nat)(locals s 1%nat),s)->
 DeclReads p call fields read(declMemberState s)->
 step p call(declIteration memberName fields required)s=Ok(declIterationModel read fields required s).
Proof.
 intros Member Reads;unfold declIteration;cbn[step evalArgs evalE bind];rewrite Member;cbn[bind].
 apply decl_after;exact Reads.
Qed.
Lemma decl_member_heap s:heap(declMemberState s)=heap s.
Proof. unfold declMemberState;cbn[setLocs setLoc heap];reflexivity. Qed.
Lemma decl_iteration_heap read fields required s:
 heap(snd(declIterationModel read fields required s))=heap s.
Proof.
 unfold declIterationModel;rewrite <-(decl_member_heap s).
 generalize(declMemberState s);intro ready;unfold declAfterModel.
 destruct(eqb(locals ready 3%nat)(W 0)),(eqb(locals ready 3%nat)(W 1));try reflexivity.
 unfold declContinueModel;pose proof(decl_fields_heap read fields ready)as Heap.
 destruct(declFieldsModel read fields ready)as[q last];destruct q;cbn[declNext setLoc heap]in *;exact Heap.
Qed.
Lemma decl_iteration_signal read fields required s:
 fst(declIterationModel read fields required s)<>Broke.
Proof.
 unfold declIterationModel;generalize(declMemberState s);intro ready;unfold declAfterModel.
 destruct(eqb(locals ready 3%nat)(W 0)),(eqb(locals ready 3%nat)(W 1));try discriminate.
 unfold declContinueModel;pose proof(decl_fields_signal read fields ready)as Signal.
 destruct(declFieldsModel read fields ready)as[q last];destruct q;cbn in *;congruence.
Qed.
End AguaLFrontDeclIteration.
Print Assumptions AguaLFrontDeclIteration.decl_iteration.
