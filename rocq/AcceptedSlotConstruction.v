(** Ordered recursive slots from old positivity checks and later class
    metadata, without assuming operational monotonicity of either checker. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono U4Slots
  FieldWalkFacts FieldInvariants FlatBlockAccess CtorDataExtraction FlatRecordedData RecursiveMinor
  ClassReadBounds ClassCtorFacts ClassFieldBounds GeneratedSlotKinds CheckedRecursivePaths GeneratedSlotList GrowingSlotKinds CheckedSlotCounts GeneratedSlotModel GeneratedSlotTargets ClassMemberTargets FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedSlotConstruction.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono GeneratedSlotList.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(ids:nat->list Expr).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem checked_rows:forall classenv p tys rd ms c ca x table holes out d,
  ctxNames ctx=InductiveBlocks.memberNames p->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops classenv p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  exists slots,Forall2(Matches ctx ids d)(rows x)slots /\ Forall(RecursiveMinor.SlotOk ctx ids d)slots.
Proof.
  intros classenv p tys rd ms c ca x table holes out d hnames hmatch hs hparams hc hsub hu hin.
  assert(hchoose:forall row,In row(rows x)->exists s,Matches ctx ids d row s).
  { intros[j[cls tele]]hrow;destruct(rows_member x j cls tele hrow)as[hj hk].
    destruct(GrowingSlotKinds.checked_slot C M H cval env phi ops ctx ids whnf_reading former_arity
      classenv p tys rd ms c ca x table holes out d j cls tele hnames hmatch hs hparams hc hsub hu hin hk)as[s[hi[hsok htarget]]].
    destruct hmatch as[[hdr hguards][hncount hrest]].
    destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf_reading _ _ _ _ _ _ _ hdr hs)as[_[hfields hleaf]].
    destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hlen]].
    destruct hsok as[hkind[hkt[hnormal hpath]]].
    rewrite hi in hkind,hnormal,hpath.
    pose proof(CheckedSlotCounts.count ops classenv p tys rd ms c ca x table ctx d j cls tele
      (RecursiveMinor.slotNormal s)(RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)(RecursiveMinor.slotTarget s)ids
      hc hsub hu hin ltac:(lia)hfields ltac:(rewrite hlen;exact hleaf)hparams hk hnormal hpath htarget)as ht.
    exists s;split;[exact hi|split;[|split;[exact htarget|symmetry;exact ht]]].
    unfold RecursiveMinor.SlotOk;rewrite hi;split;[exact hkind|split;[exact hkt|split;[exact hnormal|exact hpath]]]. }
  destruct(choose_list _ _ (Matches ctx ids d)(rows x)hchoose)as[slots hslots];exists slots;split;[exact hslots|].
  clear -hslots;induction hslots as[|row s rs ss hm ht ih];[constructor|].
  constructor;[exact(proj1(proj2 hm))|exact ih].
Qed.
Theorem checked_slots:forall classenv p tys rd ms c ca x table holes out d,
  ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->ClassMemberTargets.NameMap p ms->
  Forall(ClassReadBounds.SlotBound(length ms))(readSlots rd)->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops classenv p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  exists slots,Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)slots /\ Forall(RecursiveMinor.SlotOk ctx ids d)slots.
Proof.
  intros classenv p tys rd ms c ca x table holes out d hnames huniq hmap hbounds hdata hs hparams hc hsub hu hin.
  destruct(checked_rows classenv p tys rd ms c ca x table holes out d hnames hdata hs hparams hc hsub hu hin)as[slots[hslots hok]].
  exists slots;split;[|exact hok];apply(GeneratedSlotModel.strengthen_list _ _ _ _ _ _ hslots).
  intros[j[cls tele]]s hrow hmatch;split;[exact hmatch|].
  destruct hmatch as[hi[hsok[ht htele]]];destruct(GeneratedSlotList.rows_member x j cls tele hrow)as[hjb hj].
  destruct hdata as[[hdr hguards][hncount hrest]].
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf_reading _ _ _ _ _ _ _ hdr hs)as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hlen]].
  exact(GeneratedSlotTargets.checked_target ops classenv p tys rd ms c ca x table ctx d ids j cls tele s
    hnames huniq hmap hbounds hc hsub hu hin ltac:(rewrite hlen;exact hncount)
    hfields ltac:(rewrite hlen;exact hleaf)hparams hj hi hsok ht).
Qed.
Theorem checked:forall classenv p tys params ctors rd majors ms c ca x table holes out d,
  ctxNames ctx=InductiveBlocks.memberNames p->Name_nodup(ctxNames ctx)=true->
  checkBlockClasses ops env p params ctors=ret(rd,majors)->classesNfs ops classenv p tys table majors=ret ms->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops classenv p tys rd ms c ca=ret x->
  NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  exists slots,Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)slots /\ Forall(RecursiveMinor.SlotOk ctx ids d)slots.
Proof.
  intros classenv p tys params ctors rd majors ms c ca x table holes out d hn hu hc hf hd hs hp hctor htable hin.
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ hc)as[hlen[hb hr]].
  rewrite <-(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ hf)in hb.
  assert(hmap:ClassMemberTargets.NameMap p ms).
  { eapply ClassMemberTargets.classesNfs_names;[eapply ClassMemberTargets.checked_names;exact hc|exact hf]. }
  pose proof(proj1(ClassFieldBounds.classCtorOf_bounds _ _ _ _ _ _ _ _ _ hb hctor))as hclass.
  apply(checked_slots classenv p tys rd ms c ca x table holes out d hn(FormerCheckFacts.name_nodup_true _ hu)hmap hb hd hs hp hctor).
  - intros e he;exact(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ hf(nth c ms defaultMajor)(nth_In _ _ hclass)e he).
  - exact htable.
  - exact hin.
Qed.
End Checked.
End AcceptedSlotConstruction.
Print Assumptions AcceptedSlotConstruction.checked.
