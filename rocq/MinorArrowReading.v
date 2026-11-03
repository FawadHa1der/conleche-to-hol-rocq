(** Assemble the exact ordered generated IH types into the graph minor's
    nondependent arrow telescope. Individual row readings are supplied by
    GeneratedMinorSlotReading.runtime_row, including earlier IH arguments. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping HoleMono FlatTeleAcc RecursiveHypothesis RecursiveMinor RecursiveSlotModel BlockHoleFacts
  GeneratedSlotList GeneratedMinorReading.
Import ListNotations.
Unset Implicit Arguments.
Module MinorArrowReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem arrows:forall fs tys dep rho,length tys=length fs->
  (forall j e,nth_error fs j=Some e->forall prior,length prior=j->
    interp cval env phi(HoleMonotonicity.consList prior rho)(readAt(dep+j)e)=nth j tys(P.pt C M))->forall last,
  RecursiveHypothesis.piArgs C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)(fun _=>last)=
    RecursiveMinor.arrowTypes C M H tys last.
Proof.
  induction fs;intros[|t tys]dep rho hlen hrows last;try discriminate;[reflexivity|].
  cbn[FlatTelescopeAccessibility.readFields RecursiveHypothesis.piArgs RecursiveMinor.arrowTypes].
  pose proof(hrows 0 a eq_refl[]eq_refl)as he;rewrite Nat.add_0_r in he;cbn[HoleMonotonicity.consList nth]in he;unfold ST in he;unfold ST.
  rewrite he.
  apply piV_congr;intros x hx;apply IHfs;[cbn[length]in hlen;lia|].
  intros j e hj prior hp;pose proof(hrows(S j)e hj(x::prior)ltac:(cbn[length];lia))as hr.
  cbn[HoleMonotonicity.consList nth]in hr;replace(dep+S j)with(S dep+j)in hr by lia;exact hr.
Qed.
Theorem arrows_leaf:forall fs tys dep rho,length tys=length fs->
  (forall j e,nth_error fs j=Some e->forall prior,length prior=j->
    interp cval env phi(HoleMonotonicity.consList prior rho)(readAt(dep+j)e)=nth j tys(P.pt C M))->forall leaf last,
  (forall prior,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)prior->leaf prior=last)->
  RecursiveHypothesis.piArgs C M H cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)leaf=
    RecursiveMinor.arrowTypes C M H tys last.
Proof.
  intros fs tys dep rho hl hr leaf last he;etransitivity;[apply(RecursiveSlotModel.types_congr C M H cval env phi);exact he|apply arrows;assumption].
Qed.
Theorem generated_arrows:forall g x dep fvs ws ihs slots(value:RecursiveMinor.Slot->V)rho,
  optionMapM(GeneratedMinorReading.ihType g x dep fvs ws)(seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  length slots=length(GeneratedSlotList.rows x)->
  (forall l s,nth_error slots l=Some s->forall prior,length prior=l->exists ty,
    GeneratedMinorReading.ihType g x dep fvs ws l=Some ty /\
    interp cval env phi(HoleMonotonicity.consList prior rho)(readAt(dep+ctorNumFields x+l)ty)=value s)->forall leaf last,
  (forall prior,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields(dep+ctorNumFields x)ihs)prior->leaf prior=last)->
  RecursiveHypothesis.piArgs C M H cval env phi rho(FlatTelescopeAccessibility.readFields(dep+ctorNumFields x)ihs)leaf=
    RecursiveMinor.arrowTypes C M H(map value slots)last.
Proof.
  intros g x dep fvs ws ihs slots value rho hgen hlen hrows leaf last hleaf.
  destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hgen)as[hil hi];rewrite length_seq in hil.
  apply arrows_leaf;[rewrite length_map;lia| |exact hleaf].
  intros l ty hty prior hprior.
  assert(hl:l<length slots)by(assert(l<length ihs)by(apply nth_error_Some;rewrite hty;discriminate);lia).
  set(s:=nth l slots(RecursiveMinor.mkSlot 0 Ordinary 0 defaultExpr[]defaultExpr)).
  assert(hs:nth_error slots l=Some s)by(apply nth_error_nth';exact hl).
  destruct(hrows l s hs prior hprior)as[ty'[hactual hread]].
  assert(hseq:nth_error(seq 0(length(GeneratedSlotList.rows x)))l=Some l).
  { rewrite nth_error_seq;assert(hb:(l <? length(GeneratedSlotList.rows x))=true)by(apply Nat.ltb_lt;lia);rewrite hb;reflexivity. }
  destruct(hi l l hseq)as[t[ht htgen]];rewrite hty in ht;inversion ht;subst t.
  rewrite hactual in htgen;inversion htgen;subst ty'.
  rewrite(nth_error_nth _ _ (P.pt C M)ltac:(rewrite nth_error_map,hs;reflexivity));exact hread.
Qed.
End Reading.
End MinorArrowReading.
Print Assumptions MinorArrowReading.generated_arrows.
