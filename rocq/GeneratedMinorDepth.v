(** The prefix minor type is the same source expression when generated at
    the full rule-prefix depth. All newly opened field and IH variables
    are relocated and then abstracted; existing prefix variables stay put. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts
  OpenTyping FlatPosMono GeneratedSlotList GeneratedMinorReading GeneratedIHDepth CallDepthMove.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorDepth.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping OpenSyntaxFacts.
Lemma map_self:forall es cut dst,(forall e,In e es->fvarRange e<=cut)->
  map(CallDepthMove.move cut dst)es=es.
Proof.
  induction es;intros cut dst all;[reflexivity|cbn[map];rewrite CallDepthMove.self by(apply all;left;reflexivity)].
  rewrite IHes;[reflexivity|intros e inside;apply all;right;exact inside].
Qed.
Lemma nth_move:forall es i cut dst,
  nth i(map(CallDepthMove.move cut dst)es)defaultExpr=CallDepthMove.move cut dst(nth i es defaultExpr).
Proof. induction es;intros[|i]cut dst;cbn[nth map CallDepthMove.move];auto. Qed.
Lemma options:forall A B D(f:A->option B)(g:A->option D)(h:B->D)xs ys,
  optionMapM f xs=Some ys->(forall a,In a xs->forall b,f a=Some b->g a=Some(h b))->
  optionMapM g xs=Some(map h ys).
Proof.
  intros A B D f g h xs;induction xs;intros ys run transform;cbn[optionMapM]in run|-*.
  - inversion run;reflexivity.
  - destruct(f a)as[b|]eqn:head;try discriminate;destruct(optionMapM f xs)as[bs|]eqn:tail;try discriminate.
    inversion run;subst ys;rewrite(transform a(or_introl eq_refl)b head).
    rewrite(IHxs bs eq_refl ltac:(intros x inside;apply transform;right;exact inside));reflexivity.
Qed.
Theorem row_moved:forall g x dep fvs ws l ty,
  GeneratedMinorReading.ihType g x dep fvs ws l=Some ty->
  forall extra,fvarRange(motVar g(fst(snd(nth l(GeneratedSlotList.rows x)(0,(0,0))))))<=dep->
  GeneratedMinorReading.ihType g x(dep+extra)
    (map(CallDepthMove.move dep(dep+extra))fvs)(map(CallDepthMove.move dep(dep+extra))ws)l=
  Some(CallDepthMove.move dep(dep+extra)ty).
Proof.
  intros g x dep fvs ws l ty run extra motive;unfold GeneratedMinorReading.ihType in *.
  destruct(nth l(GeneratedSlotList.rows x)(0,(0,0)))as[i[t tele]];cbn[fst snd]in *.
  rewrite !nth_move.
  replace(dep+extra+ctorNumFields x+l)with((dep+ctorNumFields x+l)-dep+(dep+extra))by lia.
  exact(GeneratedIHDepth.moved _ _ _ _ _ _ _ run dep(dep+extra)ltac:(lia)ltac:(lia)motive).
Qed.
Theorem moved:forall g c x dep ty,
  minorTy g c x dep=Some ty->
  fvarRange(ctorDeclared x)<=dep->fvarRange(ctorWalked x)<=dep->
  fvarRange(motVar g c)<=dep->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->fvarRange a<=dep)->
  (forall row,In row(GeneratedSlotList.rows x)->fvarRange(motVar g(fst(snd row)))<=dep)->
  forall extra,minorTy g c x(dep+extra)=Some(CallDepthMove.move dep(dep+extra)ty).
Proof.
  intros g c x dep ty generated declared walked motive arguments rowMotives extra.
  destruct(GeneratedMinorReading.minor_parts _ _ _ _ _ generated)
    as[fvs[res[ws[ihs[opened[restored[rows ->]]]]]]].
  pose proof(CallDepthMove.opened _ _ _ _ _ opened dep(dep+extra)ltac:(lia))as opened'.
  rewrite Nat.sub_diag,Nat.add_0_l,CallDepthMove.self in opened' by exact declared.
  pose proof(CallDepthMove.domains _ _ _ restored dep(dep+extra))as restored'.
  rewrite CallDepthMove.self in restored' by exact walked.
  assert(rows':optionMapM(GeneratedMinorReading.ihType g x(dep+extra)
    (map(CallDepthMove.move dep(dep+extra))fvs)(map(CallDepthMove.move dep(dep+extra))ws))
    (seq 0(length(GeneratedSlotList.rows x)))=Some(map(CallDepthMove.move dep(dep+extra))ihs)).
  { apply(options _ _ _ _ _ _ _ _ rows);intros l inside ih run;apply row_moved;[exact run|].
    apply rowMotives;apply nth_In;apply in_seq in inside;lia. }
  unfold minorTy;rewrite opened';cbn[optionBind];rewrite restored';cbn[optionBind].
  change(optionBind(optionMapM(GeneratedMinorReading.ihType g x(dep+extra)
    (map(CallDepthMove.move dep(dep+extra))fvs)(map(CallDepthMove.move dep(dep+extra))ws))
    (seq 0(length(GeneratedSlotList.rows x))))
    (fun hs=>Some(closeTelescope(map fvarTypeD(map(CallDepthMove.move dep(dep+extra))fvs)++hs)(dep+extra)
      (GeneratedMinorReading.conclusion g c x(map(CallDepthMove.move dep(dep+extra))fvs)
        (CallDepthMove.move dep(dep+extra)res))))=
    Some(CallDepthMove.move dep(dep+extra)(closeTelescope(map fvarTypeD fvs++ihs)dep
      (GeneratedMinorReading.conclusion g c x fvs res)))).
  rewrite rows';cbn[optionBind];f_equal.
  rewrite(GeneratedIHDepth.opener_types _ _ _ _ _ opened dep(dep+extra)ltac:(lia)),<-map_app.
  assert(conclusion:CallDepthMove.move dep(dep+extra)(GeneratedMinorReading.conclusion g c x fvs res)=
    GeneratedMinorReading.conclusion g c x(map(CallDepthMove.move dep(dep+extra))fvs)
      (CallDepthMove.move dep(dep+extra)res)).
  { unfold GeneratedMinorReading.conclusion;rewrite CallDepthMove.apps,!map_app;cbn[map].
    rewrite CallDepthMove.apps,map_app;cbn[CallDepthMove.move].
    rewrite(CallDepthMove.self(motVar g c)dep(dep+extra)motive),
      (map_self _ dep(dep+extra)arguments),CallDepthMove.args,skipn_map;reflexivity. }
  rewrite <-conclusion.
  pose proof(GeneratedIHDepth.telescope_move(map fvarTypeD fvs++ihs)
    (GeneratedMinorReading.conclusion g c x fvs res)dep dep(dep+extra)ltac:(lia)ltac:(lia))as closed.
  rewrite Nat.sub_diag,Nat.add_0_l in closed;exact closed.
Qed.
Theorem depth:forall g c x dep ty,
  minorTy g c x dep=Some ty->fvarRange ty<=dep->
  fvarRange(ctorDeclared x)<=dep->fvarRange(ctorWalked x)<=dep->fvarRange(motVar g c)<=dep->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->fvarRange a<=dep)->
  (forall row,In row(GeneratedSlotList.rows x)->fvarRange(motVar g(fst(snd row)))<=dep)->
  forall extra,minorTy g c x(dep+extra)=Some ty.
Proof.
  intros g c x dep ty run bounded declared walked motive arguments rows extra.
  rewrite(moved _ _ _ _ _ run declared walked motive arguments rows extra),CallDepthMove.self by exact bounded;reflexivity.
Qed.
End GeneratedMinorDepth.
Print Assumptions GeneratedMinorDepth.depth.
