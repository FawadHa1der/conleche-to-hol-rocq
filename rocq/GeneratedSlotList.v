(** Finite, ordered slot witnesses for exactly the source generator's
    recursive-field enumeration. The list is constructed from accepted
    checks in Prop, without functional choice or a caller-supplied slot
    correctness family. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono U4Slots
  FieldWalkFacts FieldInvariants FlatBlockAccess CtorDataExtraction FlatRecordedData RecursiveMinor
  ClassFieldBounds GeneratedSlotKinds CheckedRecursivePaths.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedSlotList.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Definition rows x:=filterMap(fun i=>match nth i(ctorKinds x)FieldOrdinary with
  FieldRecursive c tele=>Some(i,(c,tele))|FieldOrdinary=>None end)(seq 0(ctorNumFields x)).
Lemma nth_recursive:forall ks i c tele,nth i ks FieldOrdinary=FieldRecursive c tele->nth_error ks i=Some(FieldRecursive c tele).
Proof. induction ks;intros[|i]c tele hn;try discriminate;cbn[nth nth_error]in *;[rewrite hn;reflexivity|apply IHks;exact hn]. Qed.
Theorem rows_member:forall x j c tele,In(j,(c,tele))(rows x)->j<ctorNumFields x /\ nth_error(ctorKinds x)j=Some(FieldRecursive c tele).
Proof.
  intros x j c tele hr;unfold rows in hr;apply ClassFieldBounds.filterMap_In in hr as[i[hi he]].
  destruct(nth i(ctorKinds x)FieldOrdinary)as[|cl n]eqn:hk;try discriminate;inversion he;subst.
  split;[apply in_seq in hi;lia|apply nth_recursive;exact hk].
Qed.
Lemma choose_list:forall A D(P:A->D->Prop)xs,(forall x,In x xs->exists y,P x y)->exists ys,Forall2 P xs ys.
Proof.
  intros A D P xs;induction xs as[|x xs ih];intro hp;[exists[];constructor|].
  destruct(hp x(or_introl eq_refl))as[y hy];destruct(ih(fun a ha=>hp a(or_intror ha)))as[ys hys];exists(y::ys);constructor;assumption.
Qed.
Definition Matches ctx ids d(row:nat*(nat*nat))s:=RecursiveMinor.slotIndex s=fst row /\
  RecursiveMinor.SlotOk ctx ids d s /\ RecursiveMinor.slotTarget s<length(ctxNames ctx) /\
  length(RecursiveMinor.slotDomains s)=snd(snd row).
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(ids:nat->list Expr).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem checked_rows:forall p tys rd ms c ca x table holes out d g recOf rlvls rhs,
  ctxNames ctx=InductiveBlocks.memberNames p->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops env p tys rd ms c ca=ret x->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->In e table)->NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->
  classGenRule g recOf rlvls c x=Some rhs->exists slots,Forall2(Matches ctx ids d)(rows x)slots /\ Forall(RecursiveMinor.SlotOk ctx ids d)slots.
Proof.
  intros p tys rd ms c ca x table holes out d g recOf rlvls rhs hnames hmatch hs hparams hc hsub hu hin hg.
  assert(hchoose:forall row,In row(rows x)->exists s,Matches ctx ids d row s).
  { intros[j[cls tele]]hrow;destruct(rows_member x j cls tele hrow)as[hj hk].
    destruct(GeneratedSlotKinds.checked_slot C M H cval env phi ops ctx ids whnf_reading former_arity
      p tys rd ms c ca x table holes out d j cls tele hnames hmatch hs hparams hc hsub hu hin hk)as[s[hi[hsok htarget]]].
    destruct hmatch as[[hdr hguards][hncount hrest]].
    destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf_reading _ _ _ _ _ _ _ hdr hs)as[_[hfields hleaf]].
    destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hlen]].
    destruct hsok as[hkind[hkt[hnormal hpath]]].
    rewrite hi in hkind,hnormal,hpath.
    destruct(CheckedRecursivePaths.checked_generated_path ops env p tys rd ms c ca x table ctx d g recOf rlvls rhs j cls tele
      (RecursiveMinor.slotNormal s)(RecursiveMinor.slotDomains s)(RecursiveMinor.slotLeaf s)(RecursiveMinor.slotTarget s)ids
      hc hsub hu hin ltac:(lia)hfields ltac:(rewrite hlen;exact hleaf)hparams hk hnormal hpath htarget hg)as[ht hpaths].
    exists s;split;[exact hi|split;[|split;[exact htarget|symmetry;exact ht]]].
    unfold RecursiveMinor.SlotOk;rewrite hi;split;[exact hkind|split;[exact hkt|split;[exact hnormal|exact hpath]]]. }
  destruct(choose_list _ _ (Matches ctx ids d)(rows x)hchoose)as[slots hslots];exists slots;split;[exact hslots|].
  clear -hslots;induction hslots as[|row s rs ss hm ht ih];[constructor|].
  constructor;[exact(proj1(proj2 hm))|exact ih].
Qed.
End Checked.
End GeneratedSlotList.
Print Assumptions GeneratedSlotList.checked_rows.
