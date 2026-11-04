(** Computed member positions supply the motive/minor values used by the
    graph, and checked recursive targets supply the original root images.
    These are consequences of source coverage and own-class metadata. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockHoleFacts ClassOwnMetadata ClassMajorFacts ClassMotiveOrder CheckedRecursivePaths
  FlatBlockAccess RecursiveMinor GeneratedSlotList GeneratedSlotModel BlockPrefixPositions PrefixParameterValues.
Import ListNotations.
Unset Implicit Arguments.
Module BlockPrefixBindings.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem matched_root:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  forall ctors ms,Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms->
  forall ids d row s,GeneratedSlotModel.Matches ctx ids d ms row s->
  exists name levels ps,nestHoleImg ctx[](ctxNumParams ctx+RecursiveMinor.slotTarget s)=Some(mkAppN(EConst name levels)ps) /\
    majorNumParams(nth(fst(snd row))ms defaultMajor)=length ps.
Proof.
  intros p cvs find ctx holes hb ctors ms hown ids d [i[c tele]]s[hm ht].
  destruct hm as[hi[hok[hbound hlen]]];cbn[fst snd]in ht|-*.
  assert(hc:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in ht by assumption;discriminate]. }
  rewrite Forall_forall in hown;specialize(hown _ (nth_In ms defaultMajor hc)(RecursiveMinor.slotTarget s)ht).
  destruct hown as[_[_[_[hnum _]]]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hb)as[_[_[hn[hl _]]]].
  exists(nth(RecursiveMinor.slotTarget s)(ctxNames ctx)NAnon),(map LParam(ctxLps ctx)),(ctxParams ctx);split.
  - apply CheckedRecursivePaths.root_image;exact hbound.
  - rewrite hnum,hl;lia.
Qed.
Section Values.
Context{V:Type}(default:V).
Definition motives g(values:list V)member:=nth(BlockPrefixPositions.motivePos g member)values default.
Definition minors g ctors(values:list V)member j:=nth(BlockPrefixPositions.minorPos g ctors member j)values default.
Theorem motive_prefix:forall k g rd ms member cls pos dep values,
  genClasses g=ms->genSlots g=readSlots rd->ClassMajorFacts.Coverage k ms->member<k->
  majorMember(nth cls ms defaultMajor)=Some member->motiveSlot rd cls=Some pos->genNumParams g+pos<dep->
  motives g values member=nth(genNumParams g+pos)(firstn dep values)default.
Proof.
  intros k g rd ms member cls pos dep values hg hs hc hm hmember hp hdep;unfold motives.
  rewrite(BlockPrefixPositions.motive_position k g rd ms member cls pos hg hs hc hm hmember hp),PrefixParameterValues.nth_firstn by exact hdep;reflexivity.
Qed.
Theorem minor_value:forall k g rd ms ctors member cls pos cv nf j cs ihs values,
  genClasses g=ms->genSlots g=readSlots rd->ClassMajorFacts.Coverage k ms->member<k->
  majorMember(nth cls ms defaultMajor)=Some member->nth_error ctors member=Some cs->nth_error cs j=Some(cv,nf)->
  classMinorSlot rd cls(cv_name cv)=ret(pos,ihs)->minors g ctors values member j=nth(genNumParams g+pos)values default.
Proof.
  intros k g rd ms ctors member cls pos cv nf j cs ihs values hg hs hc hm hmember hcs hj hp;unfold minors.
  rewrite(BlockPrefixPositions.minor_position k g rd ms ctors member cls pos cv nf j cs ihs hg hs hc hm hmember hcs hj hp);reflexivity.
Qed.
Theorem own_motive:forall k g rd ms member cls minorpos ctor ihs position values,
  genClasses g=ms->genSlots g=readSlots rd->ClassMajorFacts.Coverage k ms->member<k->
  majorMember(nth cls ms defaultMajor)=Some member->ClassMotiveOrder.Ordered 0(readSlots rd)->
  classMinorSlot rd cls ctor=ret(minorpos,ihs)->motiveSlot rd cls=Some position->
  motives g values member=nth(genNumParams g+position)(firstn(genNumParams g+minorpos)values)default.
Proof.
  intros k g rd ms member cls minorpos ctor ihs position values hg hs hc hm hmember ho hminor hp.
  destruct(ClassMotiveOrder.minor_before _ _ _ _ _ ho hminor)as[[pos[hpos hbound]]rest].
  rewrite hp in hpos;inversion hpos;subst pos.
  apply(motive_prefix k g rd ms member cls position(genNumParams g+minorpos)values hg hs hc hm hmember hp);lia.
Qed.
End Values.
End BlockPrefixBindings.
Print Assumptions BlockPrefixBindings.matched_root.
Print Assumptions BlockPrefixBindings.own_motive.
