(** Structural facts about the actual single constructor table used by
    pinned LsStore.intern. No cons/view or derived-column correctness is
    assumed here. The existing raw interner and its modular fresh handle
    are reused; bounds enter only the fresh-handle decoding lemmas. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleEta
 AguaLArenaTable AguaLArenaColumns AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListTypedIntern AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLsStore AguaLArenaTypedLsWF.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleEta
 AguaLArenaTable AguaLArenaColumns AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListTypedIntern AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLsStore AguaLArenaTypedLsWF.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLsInternWFTables.

Lemma lsi_nth_append A (xs:list A) x i :
 nth_error(xs++[x])i=if Nat.eqb i(List.length xs)then Some x else nth_error xs i.
Proof.
 revert i;induction xs as[|a xs IH].
 - intros[|i];cbn[nth_error List.length Nat.eqb app];rewrite ?nth_error_nil;reflexivity.
 - intros[|i];cbn[nth_error List.length Nat.eqb app];[reflexivity|apply IH].
Qed.
Lemma lsi_nth_end A (xs:list A) : nth_error xs(List.length xs)=None.
Proof. induction xs as[|x xs IH];cbn[nth_error List.length];[reflexivity|exact IH]. Qed.
Lemma lsi_nth_append_old A (xs:list A) x i fallback :
 (i<List.length xs)%nat -> nth i(xs++[x])fallback=nth i xs fallback.
Proof.
 revert i;induction xs as[|a xs IH];intros[|i]Less;cbn[List.length]in Less;
 cbn[nth app];try lia;try reflexivity;apply IH;lia.
Qed.
Lemma lsi_nth_append_new A (xs:list A) x fallback : nth(List.length xs)(xs++[x])fallback=x.
Proof. induction xs as[|a xs IH];cbn[List.length nth app];[reflexivity|exact IH]. Qed.

Definition lsiAtNew (tb:LsTables) (h:handle LevelsKind) : bool :=
 (tag h=?0)&&Nat.eqb(Z.to_nat(index h))(List.length(nodes tb)).
Theorem lsi_table_push_view tb key d fresh h :
 lsTableGet(push levelListEq tb key d fresh)h=
 if lsiAtNew tb h then Some key else lsTableGet tb h.
Proof.
 unfold lsTableGet,lsiAtNew;cbn[push nodes].
 destruct(tag h=?0);cbn[andb];[apply lsi_nth_append|reflexivity].
Qed.
Theorem lsi_table_push_inv tb key d fresh h value :
 lsTableGet(push levelListEq tb key d fresh)h=Some value ->
 lsTableGet tb h=Some value \/ (lsiAtNew tb h=true /\ value=key).
Proof.
 rewrite lsi_table_push_view;destruct(lsiAtNew tb h)eqn:At;intro View.
 - right;split;[reflexivity|injection View as Same;symmetry;exact Same].
 - left;exact View.
Qed.
Theorem lsi_table_narrow tb h value : lsTableGet tb h=Some value -> isWide h=false.
Proof.
 intro View;unfold lsTableGet in View;destruct(isWide h)eqn:Wide;[|reflexivity].
 assert(Tag:tag h=4)by(unfold tag;rewrite Wide;reflexivity).
 rewrite Tag in View;discriminate.
Qed.
Theorem lsi_fresh_fields tr count : 0<=tr<2 -> Z.of_nat count<lsIndexCap ->
 isWide(freshListHandle tr count)=false /\ tag(freshListHandle tr count)=0 /\
 tier(freshListHandle tr count)=tr /\ index(freshListHandle tr count)=Z.of_nat count.
Proof.
 intros Tier Cap;apply narrow_fields;[lia|exact Tier|].
 unfold lsIndexCap in Cap;split;[apply Nat2Z.is_nonneg|exact Cap].
Qed.
Theorem lsi_fresh_at_new tb tier : 0<=tier<2 -> Z.of_nat(List.length(nodes tb))<lsIndexCap ->
 lsiAtNew tb(freshListHandle tier(List.length(nodes tb)))=true.
Proof.
 intros Tier Cap;destruct(lsi_fresh_fields tier(List.length(nodes tb))Tier Cap)as[Wide[Tag[T Index]]].
 unfold lsiAtNew;rewrite Tag,Index,Nat2Z.id,Nat.eqb_refl;reflexivity.
Qed.
Lemma lsi_tier_persistent (h:handle LevelsKind) : tier h=if persistent h then 0 else 1.
Proof.
 pose proof(handle_tier_bound LevelsKind h)as Bound;unfold persistent.
 destruct(tier h=?0)eqn:Tier;[apply Z.eqb_eq in Tier;exact Tier|apply Z.eqb_neq in Tier;lia].
Qed.
Theorem lsi_at_new_handle tb tr h : 0<=tr<2 -> Z.of_nat(List.length(nodes tb))<lsIndexCap ->
 isWide h=false -> lsiAtNew tb h=true ->
 persistent h=persistent(freshListHandle tr(List.length(nodes tb))) ->
 h=freshListHandle tr(List.length(nodes tb)).
Proof.
 intros Tier Cap Wide At Pers;destruct(lsi_fresh_fields tr(List.length(nodes tb))Tier Cap)
  as[NewWide[NewTag[NewTier NewIndex]]].
 unfold lsiAtNew in At;apply Bool.andb_true_iff in At;destruct At as[Tag Index].
 apply Z.eqb_eq in Tag;apply Nat.eqb_eq in Index;apply(f_equal Z.of_nat)in Index.
 rewrite Z2Nat.id in Index by exact(proj1(handle_index_bound LevelsKind h)).
 apply handle_fields_ext.
 - rewrite Wide,NewWide;reflexivity.
 - rewrite NewTag;exact Tag.
 - rewrite(lsi_tier_persistent h),(lsi_tier_persistent(freshListHandle tr(List.length(nodes tb)))),Pers;reflexivity.
 - rewrite NewIndex;exact Index.
Qed.
Theorem lsi_table_derived_old tb key d fresh h value : LsTablesSized tb ->
 lsTableGet tb h=Some value -> lsTableDerAt(push levelListEq tb key d fresh)h=lsTableDerAt tb h.
Proof.
 intros Sized;unfold lsTableGet,lsTableDerAt;destruct(tag h=?0);[|intro View;reflexivity].
 intro View;unfold derivedAt;cbn[push derived];apply lsi_nth_append_old.
 unfold LsTablesSized in Sized;rewrite Sized;apply nth_error_Some;rewrite View;discriminate.
Qed.
Theorem lsi_table_derived_new tb key d tr : LsTablesSized tb -> 0<=tr<2 ->
 Z.of_nat(List.length(nodes tb))<lsIndexCap ->
 lsTableDerAt(push levelListEq tb key d(freshListHandle tr(List.length(nodes tb))))
  (freshListHandle tr(List.length(nodes tb)))=d.
Proof.
 intros Sized Tier Cap;destruct(lsi_fresh_fields tr(List.length(nodes tb))Tier Cap)
  as[Wide[Tag[T Index]]].
 unfold lsTableDerAt;rewrite Tag,Index,Nat2Z.id.
 change(nth(List.length(nodes tb))(derived tb++[d])defaultLDer=d).
 unfold LsTablesSized in Sized;rewrite <-Sized;apply lsi_nth_append_new.
Qed.
Theorem lsi_table_sized_push tb key d fresh : LsTablesSized tb ->
 LsTablesSized(push levelListEq tb key d fresh).
Proof.
 unfold LsTablesSized;intro Sized;cbn[push nodes derived];rewrite !app_length,Sized;reflexivity.
Qed.
Theorem lsi_table_cap_push tb key d fresh : Z.of_nat(List.length(nodes tb))<lsIndexCap ->
 forall value,Z.of_nat(lsTableSizeOf(push levelListEq tb key d fresh)value)<=lsIndexCap.
Proof.
 intros Cap value;unfold lsTableSizeOf;cbn[push nodes];rewrite app_length,Nat2Z.inj_add;
 cbn[List.length Z.of_nat];lia.
Qed.

(** These are transparent names for the existing interner's miss branch. *)
Definition lsiSelected (st:LsStore) : LsTables := if lsScratchOn st then lsScr st else lsPers st.
Definition lsiFresh (st:LsStore) : handle LevelsKind :=
 freshListHandle(if lsScratchOn st then 1 else 0)(List.length(nodes(lsiSelected st))).
Definition lsiAppend (mixHash:word->word->word) (st:LsStore) (key:LsNodeView) : LsStore :=
 withLsTables st
  (if lsScratchOn st then lsPers st else push levelListEq(lsPers st)key(lsDerOfView mixHash st key)(lsiFresh st))
  (if lsScratchOn st then push levelListEq(lsScr st)key(lsDerOfView mixHash st key)(lsiFresh st)else lsScr st).

Theorem lsi_intern_find mixHash st key : lsStoreIntern mixHash st key=
 match lsStoreFind st key with Some h=>(st,h)|None=>(lsiAppend mixHash st key,lsiFresh st)end.
Proof.
 unfold lsStoreIntern,lsStoreFind,lsiAppend,lsiFresh,lsiSelected.
 destruct(find levelListEq(lsPers st)key);[reflexivity|].
 destruct(lsScratchOn st);[destruct(find levelListEq(lsScr st)key)|];reflexivity.
Qed.
Theorem lsi_fresh_pers st key : lsStoreCapOK st key -> persistent(lsiFresh st)=negb(lsScratchOn st).
Proof.
 intro Cap;destruct(lsi_fresh_fields(if lsScratchOn st then 1 else 0)(List.length(nodes(lsiSelected st)))
  ltac:(destruct(lsScratchOn st);lia)Cap)as[Wide[Tag[Tier Index]]].
 unfold persistent,lsiFresh;rewrite Tier;destruct(lsScratchOn st);reflexivity.
Qed.
Theorem lsi_append_new_view mixHash st key : lsStoreCapOK st key ->
 lsStoreView(lsiAppend mixHash st key)(lsiFresh st)=Some key.
Proof.
 intro Cap;pose proof(lsi_fresh_at_new(lsiSelected st)(if lsScratchOn st then 1 else 0)
  ltac:(destruct(lsScratchOn st);lia)Cap)as At.
 change(lsiAtNew(lsiSelected st)(lsiFresh st)=true)in At.
 unfold lsStoreView;rewrite(lsi_fresh_pers st key Cap).
 cbn[lsiAppend withLsTables lsPers lsScr lsScratchOn];unfold lsiSelected in At;
 destruct(lsScratchOn st);cbn[negb];rewrite lsi_table_push_view,At;reflexivity.
Qed.
Theorem lsi_append_mono mixHash st key h value : lsStoreView st h=Some value ->
 lsStoreView(lsiAppend mixHash st key)h=Some value.
Proof.
 unfold lsStoreView;cbn[lsiAppend withLsTables lsPers lsScr lsScratchOn].
 destruct(persistent h);destruct(lsScratchOn st);intro View;try exact View;
 eapply ls_table_push_preserves_view;exact View.
Qed.
Theorem lsi_append_inv mixHash st key h value : lsStoreCapOK st key ->
 lsStoreView(lsiAppend mixHash st key)h=Some value ->
 lsStoreView st h=Some value \/ (h=lsiFresh st /\ value=key).
Proof.
 intros Cap View;pose proof(lsi_fresh_pers st key Cap)as NewPers.
 assert(Ext:forall tb,tb=lsiSelected st ->
  lsTableGet(push levelListEq tb key(lsDerOfView mixHash st key)(lsiFresh st))h=Some value ->
  persistent h=persistent(lsiFresh st) ->
  lsTableGet tb h=Some value \/ (h=lsiFresh st /\ value=key)).
 { intros tb Selected Get Tier;destruct(lsi_table_push_inv tb key(lsDerOfView mixHash st key)(lsiFresh st)h value Get)
    as[Old|[At Same]];[left;exact Old|right;split;[|exact Same]].
   subst tb;unfold lsiFresh;apply lsi_at_new_handle.
   - destruct(lsScratchOn st);lia.
   - exact Cap.
   - eapply lsi_table_narrow;exact Get.
   - exact At.
   - exact Tier. }
 unfold lsStoreView in View|-*;cbn[lsiAppend withLsTables lsPers lsScr lsScratchOn]in View.
 destruct(persistent h)eqn:Pers;destruct(lsScratchOn st)eqn:On;try(left;exact View);try discriminate.
 - destruct(Ext(lsPers st)ltac:(unfold lsiSelected;rewrite On;reflexivity)View
   ltac:(rewrite NewPers;rewrite ?On,?Pers;reflexivity))as[Old|New];[left;exact Old|right;exact New].
 - destruct(Ext(lsScr st)ltac:(unfold lsiSelected;rewrite On;reflexivity)View
   ltac:(rewrite NewPers;rewrite ?On,?Pers;reflexivity))as[Old|New];[left;exact Old|right;exact New].
Qed.
Theorem lsi_append_derived_old mixHash st key h value :
 LsTablesSized(lsPers st) -> LsTablesSized(lsScr st) -> lsStoreView st h=Some value ->
 lsStoreDerived(lsiAppend mixHash st key)h=lsStoreDerived st h.
Proof.
 intros P S;unfold lsStoreView,lsStoreDerived;cbn[lsiAppend withLsTables lsPers lsScr lsScratchOn].
 destruct(persistent h);destruct(lsScratchOn st);intro View;try reflexivity;try discriminate;
 eapply lsi_table_derived_old;[exact P|exact View|exact S|exact View].
Qed.
Theorem lsi_append_derived_new mixHash st key :
 LsTablesSized(lsPers st) -> LsTablesSized(lsScr st) -> lsStoreCapOK st key ->
 lsStoreDerived(lsiAppend mixHash st key)(lsiFresh st)=lsDerOfView mixHash st key.
Proof.
 intros P S Cap;assert(Sized:LsTablesSized(lsiSelected st))by(unfold lsiSelected;destruct(lsScratchOn st);assumption).
 pose proof(lsi_table_derived_new(lsiSelected st)key(lsDerOfView mixHash st key)
  (if lsScratchOn st then 1 else 0)Sized ltac:(destruct(lsScratchOn st);lia)Cap)as Der.
 change(lsTableDerAt(push levelListEq(lsiSelected st)key(lsDerOfView mixHash st key)(lsiFresh st))(lsiFresh st)=
  lsDerOfView mixHash st key)in Der.
 unfold lsStoreDerived;rewrite(lsi_fresh_pers st key Cap).
 cbn[lsiAppend withLsTables lsPers lsScr lsScratchOn];unfold lsiSelected in Der;
 destruct(lsScratchOn st);exact Der.
Qed.
Theorem lsi_append_der_view mixHash st key value :
 lsDerOfView mixHash(lsiAppend mixHash st key)value=lsDerOfView mixHash st value.
Proof. apply ls_der_of_view_only_levels;reflexivity. Qed.
Theorem lsi_append_find_p mixHash st key value :
 lsTableFind(lsPers(lsiAppend mixHash st key))value=
 if lsScratchOn st then lsTableFind(lsPers st)value else
 if levelListEq value key then Some(lsiFresh st)else lsTableFind(lsPers st)value.
Proof.
 cbn[lsiAppend withLsTables lsPers];destruct(lsScratchOn st);[reflexivity|].
 unfold lsTableFind;apply find_push;exact level_list_eq_law.
Qed.
Theorem lsi_append_find_s mixHash st key value :
 lsTableFind(lsScr(lsiAppend mixHash st key))value=
 if lsScratchOn st then
  if levelListEq value key then Some(lsiFresh st)else lsTableFind(lsScr st)value
 else lsTableFind(lsScr st)value.
Proof.
 cbn[lsiAppend withLsTables lsScr];destruct(lsScratchOn st);[|reflexivity].
 unfold lsTableFind;apply find_push;exact level_list_eq_law.
Qed.

End AguaLArenaTypedLsInternWFTables.
Print Assumptions AguaLArenaTypedLsInternWFTables.lsi_table_push_inv.
Print Assumptions AguaLArenaTypedLsInternWFTables.lsi_intern_find.
Print Assumptions AguaLArenaTypedLsInternWFTables.lsi_append_inv.
Print Assumptions AguaLArenaTypedLsInternWFTables.lsi_append_derived_new.
