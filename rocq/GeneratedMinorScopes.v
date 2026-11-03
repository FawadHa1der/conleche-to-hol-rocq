(** The actual generated IH domains are scoped at their own ordered
    binder depths. This follows from retained checked paths and the
    restoration map; generated-domain scoping is not an extra premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping
  FlatPosMono U4Slots BlockHoleFacts FieldInvariants FlatBlockAccess RecursiveMinor GeneratedSlotList
  RestoredCtorReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths RestoredRecursivePath
  RestoredPathDomains RecursiveImageFrames GeneratedIHTypeReading GeneratedMinorReading GeneratedMinorSlotReading
  GeneratedRecursorTypeReading GeneratedMinorConclusion OpenTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorScopes.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths RestoredRecursivePath.
Lemma images_safe:forall vs ds dt f,Openers dt vs->SafeImages ds dt f->
  SafeImages(ds+length vs)(dt+length vs)(imagesAfter f ds vs).
Proof.
  induction vs as[|v vs ih];intros ds dt f ho hs;[rewrite !Nat.add_0_r;exact hs|].
  destruct ho as[[ty ->]ho];cbn[imagesAfter length].
  replace(ds+S(length vs))with(S ds+length vs)by lia;
    replace(dt+S(length vs))with(S dt+length vs)by lia.
  apply ih;[exact ho|apply update_safe;exact hs].
Qed.
Lemma prefix_safe:forall fvs ds dep f i n,Openers dep fvs->SafeImages ds dep f->i<=length fvs->
  SafeImages(ds+i)(dep+length fvs+n)(imagesAfter f ds(firstn i fvs)).
Proof.
  intros fvs ds dep f i n ho hs hi.
  pose proof(images_safe(firstn i fvs)ds dep f(RecursiveImageFrames.openers_firstn fvs dep ho i)hs)as h.
  rewrite length_firstn,Nat.min_l in h by exact hi.
  pose proof(RecursiveImageFrames.safe_weaken _ _ _ h(length fvs-i+n))as h'.
  replace(dep+i+(length fvs-i+n))with(dep+length fvs+n)in h' by lia;exact h'.
Qed.
Lemma openers_nth:forall vs dep,Openers dep vs->forall i v,nth_error vs i=Some v->exists ty,v=EFVar(dep+i)ty.
Proof.
  induction vs as[|a vs ih];intros dep ho[|i]v hv;try discriminate.
  - destruct ho as[[ty ->]ho];inversion hv;subst;exists ty;f_equal;lia.
  - destruct ho as[ha ho];destruct(ih(S dep)ho i v hv)as[ty ->];exists ty;f_equal;lia.
Qed.
Theorem row_scoped:forall g x dep fvs ws ctx ids d l row s f,
  nth_error(GeneratedSlotList.rows x)l=Some row->GeneratedSlotList.Matches ctx ids d row s->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  ClosedImages f->SafeImages(hiAt ctx 0)dep f->
  length fvs=length(FlatBlockAccessibility.datumNormals d)->length fvs=ctorNumFields x->Openers dep fvs->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  Scoped dep(motVar g(fst(snd row)))->
  forall ty,GeneratedMinorReading.ihType g x dep fvs ws l=Some ty->Scoped(dep+ctorNumFields x+l)ty.
Proof.
  intros g x dep fvs ws ctx ids d l row s f hr hm hfs hleaf hc hs hlen hcount hopen hwalk hws hmot ty hty.
  pose proof(GeneratedMinorSlotReading.actual_type g x dep fvs ws ctx ids d l row s f hr hm hfs hleaf hc hlen hopen hwalk hws)as he.
  rewrite hty in he;inversion he;subst ty;clear he hty;cbn zeta.
  destruct hm as[hidx[[hk[hkind[hn hp]]][ht htele]]].
  assert(hi:RecursiveMinor.slotIndex s<length fvs).
  { rewrite hlen;apply nth_error_Some;rewrite hn;discriminate. }
  assert(hclosed:ClosedImages(imagesAfter f(hiAt ctx 0)(firstn(RecursiveMinor.slotIndex s)fvs))).
  { apply imagesAfter_closed;[exact hc|apply forall_firstn;exact(openers_closed dep fvs hopen)]. }
  pose proof(prefix_safe fvs(hiAt ctx 0)dep f(RecursiveMinor.slotIndex s)l hopen hs ltac:(lia))as hsafe.
  rewrite hcount in hsafe.
  destruct(RestoredPathDomains.reopened_scope _ _ _ _ _ _ _ hp _ _ hclosed hsafe)as[hfields hresult].
  apply RestoredCtorReading.closed_telescope_scope;[exact hfields|].
  rewrite length_map,restoredVars_length.
  apply(GeneratedIHTypeReading.body_scoped _ _ _ _ _ _ _ _
    (leafPath_open _ _ _ _ _ _ _ hp _ _ hclosed)hresult).
  - destruct hmot;split;lia.
  - destruct(openers_nth fvs dep hopen(RecursiveMinor.slotIndex s)(nth(RecursiveMinor.slotIndex s)fvs defaultExpr)
      ltac:(apply nth_error_nth';exact hi))as[t ->].
    split;cbn[fvarRange bvarBound];lia.
Qed.
Lemma fields_of_nth:forall fs dep,
  (forall l e,nth_error fs l=Some e->Scoped(dep+l)e)->ConstructorU4Slots.FieldsScoped dep fs.
Proof.
  induction fs as[|a fs ih];intros dep hs;[exact I|split].
  - replace dep with(dep+0)by lia;apply(hs 0 a);reflexivity.
  - apply ih;intros l e he;replace(S dep+l)with(dep+S l)by lia;exact(hs(S l)e he).
Qed.
Lemma forall2_nth:forall A B(P:A->B->Prop)xs ys,Forall2 P xs ys->forall l y,nth_error ys l=Some y->
  exists x,nth_error xs l=Some x /\ P x y.
Proof.
  intros A B P xs ys h;induction h;intros[|ix]v hv;try discriminate.
  - inversion hv;subst;exists x;auto.
  - exact(IHh ix v hv).
Qed.
Theorem ihs_scoped:forall g x dep fvs ws ctx ids d f slots ihs,
  Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)slots->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  ClosedImages f->SafeImages(hiAt ctx 0)dep f->
  length fvs=length(FlatBlockAccessibility.datumNormals d)->length fvs=ctorNumFields x->Openers dep fvs->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  (forall row,In row(GeneratedSlotList.rows x)->Scoped dep(motVar g(fst(snd row))))->
  optionMapM(GeneratedMinorReading.ihType g x dep fvs ws)(seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  ConstructorU4Slots.FieldsScoped(dep+ctorNumFields x)ihs.
Proof.
  intros g x dep fvs ws ctx ids d f slots ihs hslots hfs hleaf hc hs hlen hcount hopen hwalk hws hmot hih.
  destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hih)as[hil hirows].
  apply fields_of_nth;intros l ty ht.
  assert(hl:l<length(GeneratedSlotList.rows x)).
  { assert(l<length ihs)by(apply nth_error_Some;rewrite ht;discriminate);rewrite length_seq in hil;lia. }
  assert(hseq:nth_error(seq 0(length(GeneratedSlotList.rows x)))l=Some l).
  { rewrite nth_error_seq;assert(hb:(l <? length(GeneratedSlotList.rows x))=true)by(apply Nat.ltb_lt;exact hl);rewrite hb;reflexivity. }
  destruct(hirows l l hseq)as[ty'[ht' hty]];rewrite ht in ht';inversion ht';subst ty'.
  assert(hrow:nth_error(GeneratedSlotList.rows x)l=Some(nth l(GeneratedSlotList.rows x)(0,(0,0))))by(apply nth_error_nth';exact hl).
  assert(hrev:Forall2(fun s row=>GeneratedSlotList.Matches ctx ids d row s)slots(GeneratedSlotList.rows x)).
  { clear -hslots;induction hslots;constructor;assumption. }
  destruct(forall2_nth _ _ _ _ _ hrev _ _ hrow)as[s[hslot hm]].
  exact(row_scoped g x dep fvs ws ctx ids d l _ s f hrow hm hfs hleaf hc hs hlen hcount hopen hwalk hws
    (hmot _ (nth_error_In _ _ hrow))ty hty).
Qed.
End GeneratedMinorScopes.
Print Assumptions GeneratedMinorScopes.ihs_scoped.
