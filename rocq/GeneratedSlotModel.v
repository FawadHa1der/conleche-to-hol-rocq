(** The source-ordered slot list includes the exact generated class-to-LFP
    target correspondence. All SlotOk and target laws are constructed from
    accepted checks, rather than supplied as a semantic recursor kit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall
  BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono FieldWalkFacts FieldInvariants
  FlatBlockAccess CtorDataExtraction FlatRecordedData RecursiveMinor ClassReadBounds ClassFieldBounds ClassCtorFacts ClassMemberTargets FormerCheckFacts
  GeneratedSlotList GeneratedSlotTargets.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedSlotModel.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Definition Matches ctx ids d ms row s:=GeneratedSlotList.Matches ctx ids d row s /\
  majorMember(nth(fst(snd row))ms defaultMajor)=Some(RecursiveMinor.slotTarget s).
Lemma strengthen_list:forall A D(P Q:A->D->Prop)xs ys,Forall2 P xs ys->
  (forall x y,In x xs->P x y->Q x y)->Forall2 Q xs ys.
Proof.
  intros A D P Q xs ys hp;induction hp;intro hq;[constructor|constructor].
  - exact(hq x y(or_introl eq_refl)H).
  - apply IHhp;intros a b ha hab;exact(hq a b(or_intror ha)hab).
Qed.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(ids:nat->list Expr).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem checked_slots:forall p tys rd ms c ca x table holes out d g recOf rlvls rhs,
  ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->ClassMemberTargets.NameMap p ms->
  Forall(ClassReadBounds.SlotBound(length ms))(readSlots rd)->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  classGenRule g recOf rlvls c x=Some rhs->
  exists slots,Forall2(Matches ctx ids d ms)(GeneratedSlotList.rows x)slots /\ Forall(RecursiveMinor.SlotOk ctx ids d)slots.
Proof.
  intros p tys rd ms c ca x table holes out d g recOf rlvls rhs hnames huniq hmap hbounds hdata hs hparams hc hsub hu hin hg.
  destruct(GeneratedSlotList.checked_rows C M H cval env phi ops ctx ids whnf_reading former_arity
    p tys rd ms c ca x table holes out d g recOf rlvls rhs hnames hdata hs hparams hc hsub hu hin hg)as[slots[hslots hok]].
  exists slots;split;[|exact hok];apply(strengthen_list _ _ _ _ _ _ hslots).
  intros[j[cls tele]]s hrow hmatch;split;[exact hmatch|].
  destruct hmatch as[hi[hsok[ht htele]]];destruct(GeneratedSlotList.rows_member x j cls tele hrow)as[hjb hj].
  destruct hdata as[[hdr hguards][hncount hrest]].
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf_reading _ _ _ _ _ _ _ hdr hs)as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hlen]].
  exact(GeneratedSlotTargets.checked_target ops env p tys rd ms c ca x table ctx d ids j cls tele s
    hnames huniq hmap hbounds hc hsub hu hin ltac:(rewrite hlen;exact hncount)
    hfields ltac:(rewrite hlen;exact hleaf)hparams hj hi hsok ht).
Qed.
Theorem checked_block_slots:forall p tys params ctors rd majors ms c ca x table holes out d g recOf rlvls rhs,
  ctxNames ctx=InductiveBlocks.memberNames p->Name_nodup(ctxNames ctx)=true->
  checkBlockClasses ops env p params ctors=ret(rd,majors)->classesNfs ops env p tys table majors=ret ms->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops env p tys rd ms c ca=ret x->
  NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  classGenRule g recOf rlvls c x=Some rhs->
  exists slots,Forall2(Matches ctx ids d ms)(GeneratedSlotList.rows x)slots /\ Forall(RecursiveMinor.SlotOk ctx ids d)slots.
Proof.
  intros p tys params ctors rd majors ms c ca x table holes out d g recOf rlvls rhs hnames huniq hclasses hnfs hdata hs hparams hc hu hin hg.
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ hclasses)as[hlen[hbound hr]].
  rewrite <-(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ hnfs)in hbound.
  assert(hmap:ClassMemberTargets.NameMap p ms).
  { eapply ClassMemberTargets.classesNfs_names;[eapply ClassMemberTargets.checked_names;exact hclasses|exact hnfs]. }
  assert(hcvalid:c<length ms).
  { exact(proj1(ClassFieldBounds.classCtorOf_bounds _ _ _ _ _ _ _ _ _ hbound hc)). }
  apply(checked_slots p tys rd ms c ca x table holes out d g recOf rlvls rhs hnames
    (FormerCheckFacts.name_nodup_true _ huniq)hmap hbound hdata hs hparams hc).
  - intros e he;exact(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ hnfs(nth c ms defaultMajor)
      (nth_In _ _ hcvalid)e he).
  - exact hu.
  - exact hin.
  - exact hg.
Qed.
End Checked.
End GeneratedSlotModel.
Print Assumptions GeneratedSlotModel.checked_slots.
Print Assumptions GeneratedSlotModel.checked_block_slots.
