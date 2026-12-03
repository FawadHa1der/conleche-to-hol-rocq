(** Exact five-constructor LTables.push, Store.lean:577-610. The actual
    nodes, full LDer column and cons map are pushed together. Idx.mk uses
    modular UInt32 addition; bounds are hypotheses of decoding lemmas, not
    guards inserted into the raw push. All offsets remain unbounded Nat.

    get rejects wide tag-four handles, while derAt still reads that column.
    Thus lAtNew includes the narrow shape, and derived preservation uses
    an actual successful old view plus all five column alignments. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleEta
 AguaLArenaTable AguaLArenaColumns AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelOperations.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleEta
 AguaLArenaTable AguaLArenaColumns AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelOperations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelInternTables.

Definition lViewTag (v:LNodeView) : Z := match v with
 |LZeroView=>0|LSuccView _=>1|LMaxView _ _=>2|LIMaxView _ _=>3|LParamView _=>4 end.
Definition lViewEq (v w:LNodeView) : bool := match v,w with
 |LZeroView,LZeroView=>true
 |LSuccView u,LSuccView u'=>lHandleEq u u'
 |LMaxView u v,LMaxView u' v'=>lPairEq(u,v)(u',v')
 |LIMaxView u v,LIMaxView u' v'=>lPairEq(u,v)(u',v')
 |LParamView n,LParamView n'=>nParentEq n n'
 |_,_=>false end.
Lemma l_view_eq_law : EqbLaw lViewEq.
Proof.
 intros v w;destruct v as[|u|u v|u v|n];destruct w as[|u'|u' v'|u' v'|n'];
 cbn[lViewEq];try(split;intro Bad;discriminate).
 - split;intros _;reflexivity.
 - rewrite(l_handle_eq_law u u');split;intro Same;inversion Same;reflexivity.
 - rewrite(l_pair_eq_law(u,v)(u',v'));split;intro Same;inversion Same;reflexivity.
 - rewrite(l_pair_eq_law(u,v)(u',v'));split;intro Same;inversion Same;reflexivity.
 - rewrite(n_parent_eq_law n n');split;intro Same;inversion Same;reflexivity.
Qed.
Lemma l_view_eq_refl v : lViewEq v v=true.
Proof. apply l_view_eq_law;reflexivity. Qed.

Definition lFreshHandle (tb:LTables) (v:LNodeView) (tr:bits 32) : handle LevelKind :=
 narrow(lViewTag v)(HU tr)(Z.of_nat(lTableSizeOf tb v)).
Definition lTablePush (tb:LTables) (v:LNodeView) (d:LDer) (h:handle LevelKind) : LTables :=
 match v with
 |LZeroView=>MakeLTables(push(fun _ _:unit=>true)(lZeros tb)tt d h)(lSuccs tb)(lMaxs tb)(lIMaxs tb)(lParams tb)
 |LSuccView u=>MakeLTables(lZeros tb)(push lHandleEq(lSuccs tb)u d h)(lMaxs tb)(lIMaxs tb)(lParams tb)
 |LMaxView u v=>MakeLTables(lZeros tb)(lSuccs tb)(push lPairEq(lMaxs tb)(u,v)d h)(lIMaxs tb)(lParams tb)
 |LIMaxView u v=>MakeLTables(lZeros tb)(lSuccs tb)(lMaxs tb)(push lPairEq(lIMaxs tb)(u,v)d h)(lParams tb)
 |LParamView n=>MakeLTables(lZeros tb)(lSuccs tb)(lMaxs tb)(lIMaxs tb)(push nParentEq(lParams tb)n d h)
 end.
Definition lTablesPush (tb:LTables) (v:LNodeView) (d:LDer) (tr:bits 32) : LTables*handle LevelKind :=
 let h:=lFreshHandle tb v tr in(lTablePush tb v d h,h).
Theorem l_fresh_value tb v tr : value(lFreshHandle tb v tr)=
 (HU tr*2147483648+lViewTag v*67108864+Z.of_nat(lTableSizeOf tb v)) mod hmodulus.
Proof. unfold lFreshHandle,narrow;apply value_H. Qed.
Theorem l_fresh_value_uint32_index tb v tr : value(lFreshHandle tb v tr)=
 (HU tr*2147483648+lViewTag v*67108864+HU(HW(Z.of_nat(lTableSizeOf tb v)))) mod hmodulus.
Proof.
 rewrite l_fresh_value,HU_HW.
 rewrite(Z.add_mod(HU tr*2147483648+lViewTag v*67108864)(Z.of_nat(lTableSizeOf tb v))hmodulus)
  by(unfold hmodulus;lia).
 rewrite(Z.add_mod(HU tr*2147483648+lViewTag v*67108864)(Z.of_nat(lTableSizeOf tb v)mod hmodulus)hmodulus)
  by(unfold hmodulus;lia).
 rewrite Z.mod_mod by(unfold hmodulus;lia);reflexivity.
Qed.
Theorem l_fresh_fields tb v tr : 0<=HU tr<2 -> Z.of_nat(lTableSizeOf tb v)<levelIndexCap ->
 isWide(lFreshHandle tb v tr)=false /\ tag(lFreshHandle tb v tr)=lViewTag v /\
 tier(lFreshHandle tb v tr)=HU tr /\ index(lFreshHandle tb v tr)=Z.of_nat(lTableSizeOf tb v).
Proof.
 intros Tier Cap;apply narrow_fields;[destruct v;cbn[lViewTag];lia|exact Tier|].
 unfold levelIndexCap in Cap;split;[apply Nat2Z.is_nonneg|exact Cap].
Qed.

Definition lAtNew (tb:LTables) (v:LNodeView) (h:handle LevelKind) : bool :=
 (negb(isWide h)&&(tag h=?lViewTag v))&&Nat.eqb(Z.to_nat(index h))(lTableSizeOf tb v).
Theorem l_table_get_narrow tb h v : lTableGet tb h=Some v -> isWide h=false.
Proof.
 intro View;unfold lTableGet in View;destruct(isWide h)eqn:Wide;[|reflexivity].
 assert(Tag:tag h=4)by(unfold tag;rewrite Wide;reflexivity).
 rewrite Tag in View;rewrite ?Wide in View;discriminate.
Qed.

Theorem l_table_get_push tb w d fresh h :
 lTableGet(lTablePush tb w d fresh)h=if lAtNew tb w h then Some w else lTableGet tb h.
Proof.
 destruct(isWide h)eqn:Wide.
 - assert(Tag:tag h=4)by(unfold tag;rewrite Wide;reflexivity).
   unfold lTableGet,lAtNew;rewrite Tag,Wide;reflexivity.
 - destruct w as[|u|u v|u v|n];unfold lTableGet,lTablePush,lAtNew,lViewTag,lTableSizeOf;
   rewrite Wide;cbn[negb andb lZeros lSuccs lMaxs lIMaxs lParams push nodes];
   repeat match goal with |- context [Z.eqb (tag h) ?g] =>
     let E:=fresh "TagEq" in destruct(Z.eqb(tag h)g)eqn:E end;
   cbn[andb];try reflexivity;try rewrite n_nth_error_append_one;
   repeat match goal with |- context [Nat.eqb ?i ?j] => destruct(Nat.eqb i j) end;
   try reflexivity;
   exfalso;repeat match goal with
   | E : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in E
   | E : Z.eqb _ _ = false |- _ => apply Z.eqb_neq in E end;lia.
Qed.
Theorem l_at_new_absent tb w h : lAtNew tb w h=true -> lTableGet tb h=None.
Proof.
 unfold lAtNew;rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Z.eqb_eq,Nat.eqb_eq.
 intros[[Wide Tag]Index];destruct w;cbn[lViewTag lTableSizeOf]in Tag,Index;
 unfold lTableGet;rewrite Wide,Tag,Index;cbn;rewrite n_nth_error_end;reflexivity.
Qed.
Theorem l_table_push_mono tb w d fresh h v : lTableGet tb h=Some v ->
 lTableGet(lTablePush tb w d fresh)h=Some v.
Proof.
 intro View;rewrite l_table_get_push;destruct(lAtNew tb w h)eqn:At;[|exact View].
 rewrite(l_at_new_absent tb w h At)in View;discriminate.
Qed.
Theorem l_table_push_inv tb w d fresh h v : lTableGet(lTablePush tb w d fresh)h=Some v ->
 lTableGet tb h=Some v \/ (lAtNew tb w h=true /\ v=w).
Proof.
 rewrite l_table_get_push;destruct(lAtNew tb w h)eqn:At;intro View.
 - right;split;[reflexivity|injection View as Same;symmetry;exact Same].
 - left;exact View.
Qed.
Theorem l_fresh_at_new tb w tr : 0<=HU tr<2 -> Z.of_nat(lTableSizeOf tb w)<levelIndexCap ->
 lAtNew tb w(lFreshHandle tb w tr)=true.
Proof.
 intros Tier Cap;destruct(l_fresh_fields tb w tr Tier Cap)as[Wide[Tag[T Index]]].
 unfold lAtNew;rewrite Wide,Tag,Index,Nat2Z.id,Z.eqb_refl,Nat.eqb_refl;reflexivity.
Qed.
Lemma l_tier_by_persistence (h:handle LevelKind) : tier h=if persistent h then 0 else 1.
Proof.
 pose proof(handle_tier_bound LevelKind h)as Bound;unfold persistent.
 destruct(tier h=?0)eqn:Tier;[apply Z.eqb_eq in Tier;exact Tier|apply Z.eqb_neq in Tier;lia].
Qed.
Theorem l_at_new_handle tb w tr h : 0<=HU tr<2 -> Z.of_nat(lTableSizeOf tb w)<levelIndexCap ->
 lAtNew tb w h=true -> persistent h=persistent(lFreshHandle tb w tr) -> h=lFreshHandle tb w tr.
Proof.
 intros Tier Cap At Pers;destruct(l_fresh_fields tb w tr Tier Cap)as[NewWide[NewTag[NewTier NewIndex]]].
 unfold lAtNew in At;rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Z.eqb_eq,Nat.eqb_eq in At.
 destruct At as[[Wide Tag]Index];apply(f_equal Z.of_nat)in Index.
 rewrite Z2Nat.id in Index by exact(proj1(handle_index_bound LevelKind h)).
 apply handle_fields_ext.
 - rewrite Wide,NewWide;reflexivity.
 - rewrite NewTag;exact Tag.
 - rewrite(l_tier_by_persistence h),(l_tier_by_persistence(lFreshHandle tb w tr)),Pers;reflexivity.
 - rewrite NewIndex;exact Index.
Qed.
Theorem l_table_push_new tb w d tr : 0<=HU tr<2 -> Z.of_nat(lTableSizeOf tb w)<levelIndexCap ->
 lTableGet(fst(lTablesPush tb w d tr))(snd(lTablesPush tb w d tr))=Some w.
Proof.
 intros Tier Cap;cbn[lTablesPush fst snd];rewrite l_table_get_push,(l_fresh_at_new tb w tr Tier Cap);reflexivity.
Qed.
Theorem l_table_find_push tb w d fresh v : lTableFind(lTablePush tb w d fresh)v=
 if lViewEq v w then Some fresh else lTableFind tb v.
Proof.
 destruct w,v;cbn[lTablePush lTableFind lViewEq lZeros lSuccs lMaxs lIMaxs lParams];try reflexivity;
 rewrite find_push by first[exact n_unit_eq_law|exact l_handle_eq_law|exact l_pair_eq_law|exact n_parent_eq_law];reflexivity.
Qed.
Theorem l_table_push_sized tb w d fresh : LTablesSized tb -> LTablesSized(lTablePush tb w d fresh).
Proof.
 intros[Zero[Succ[Max[IMax Param]]]];destruct w;unfold LTablesSized;
 cbn[lTablePush lZeros lSuccs lMaxs lIMaxs lParams push nodes derived];
 repeat rewrite app_length;cbn[List.length];repeat split;lia.
Qed.
Theorem l_table_push_count tb w d fresh : lTableCount(lTablePush tb w d fresh)=Datatypes.S(lTableCount tb).
Proof.
 destruct w;unfold lTableCount;cbn[lTablePush lZeros lSuccs lMaxs lIMaxs lParams push nodes];
 rewrite app_length;cbn[List.length];lia.
Qed.
Theorem l_table_push_size_cases tb w d fresh v :
 lTableSizeOf(lTablePush tb w d fresh)v=lTableSizeOf tb v \/
 (lTableSizeOf(lTablePush tb w d fresh)v=Datatypes.S(lTableSizeOf tb w) /\ lTableSizeOf tb v=lTableSizeOf tb w).
Proof.
 destruct w,v;cbn[lTablePush lTableSizeOf lZeros lSuccs lMaxs lIMaxs lParams push nodes];
 try(left;reflexivity);right;rewrite app_length;cbn[List.length];(split;[lia|reflexivity]).
Qed.
Theorem l_table_push_cap tb w d fresh :
 (forall v,Z.of_nat(lTableSizeOf tb v)<=levelIndexCap) -> Z.of_nat(lTableSizeOf tb w)<levelIndexCap ->
 forall v,Z.of_nat(lTableSizeOf(lTablePush tb w d fresh)v)<=levelIndexCap.
Proof.
 intros Cap Room v;destruct(l_table_push_size_cases tb w d fresh v)as[Same|[New _]].
 - rewrite Same;apply Cap.
 - rewrite New,Nat2Z.inj_succ;lia.
Qed.
Theorem l_table_push_derived_old tb w d fresh h v : LTablesSized tb -> lTableGet tb h=Some v ->
 lTableDerAt(lTablePush tb w d fresh)h=lTableDerAt tb h.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]View;pose proof(l_table_get_narrow tb h v View)as Wide.
 unfold lTableGet in View;unfold lTableDerAt;rewrite Wide in View.
 repeat match goal with |- context [Z.eqb (tag h) ?g] =>
  let E:=fresh "TagEq" in destruct(Z.eqb(tag h)g)eqn:E end;
 destruct w;cbn[lTablePush lZeros lSuccs lMaxs lIMaxs lParams derivedAt push derived];try reflexivity;
 apply n_nth_append_before;first[rewrite Zero|rewrite Succ|rewrite Max|rewrite IMax|rewrite Param];
 eapply n_map_nth_bound;exact View.
Qed.
Theorem l_table_push_derived_new tb w d tr : LTablesSized tb -> 0<=HU tr<2 ->
 Z.of_nat(lTableSizeOf tb w)<levelIndexCap ->
 lTableDerAt(fst(lTablesPush tb w d tr))(snd(lTablesPush tb w d tr))=d.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]Tier Cap;cbn[lTablesPush fst snd].
 destruct(l_fresh_fields tb w tr Tier Cap)as[Wide[Tag[T Index]]].
 unfold lTableDerAt;rewrite Tag,Index,Nat2Z.id.
 destruct w;cbn[lViewTag lTableSizeOf lTablePush lZeros lSuccs lMaxs lIMaxs lParams derivedAt push derived];
 first[rewrite <-Zero|rewrite <-Succ|rewrite <-Max|rewrite <-IMax|rewrite <-Param];apply n_nth_append_last.
Qed.

End AguaLArenaTypedLevelInternTables.
Print Assumptions AguaLArenaTypedLevelInternTables.l_fresh_value_uint32_index.
Print Assumptions AguaLArenaTypedLevelInternTables.l_table_get_push.
Print Assumptions AguaLArenaTypedLevelInternTables.l_table_find_push.
Print Assumptions AguaLArenaTypedLevelInternTables.l_table_push_derived_new.
