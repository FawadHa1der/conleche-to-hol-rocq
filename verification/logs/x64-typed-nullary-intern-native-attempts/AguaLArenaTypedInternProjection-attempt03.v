(** Exact key, lookup, push and fresh-handle projection for all five level
    constructors and the anonymous-name constructor. These are equations
    between the existing complete tables, including cons entries. Numeric
    name keys deliberately have no global Nat-to-word equality lemma.
    Full level hashes remain in the concrete store; the physical graph
    projects only hpWord. No abstract hash is identified with physical FNV. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap AguaLArenaPairFind
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaLevelGraph AguaLArenaLevelGraphAppend
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedNameInternTables AguaLArenaTypedLevelInternTables.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap AguaLArenaPairFind
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaLevelGraph AguaLArenaLevelGraphAppend
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedNameInternTables AguaLArenaTypedLevelInternTables.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedInternProjection.

Lemma encoded_unsigned k (h:handle k) : U(encode h)=value h.
Proof.
 unfold encode;rewrite U_W;apply Z.mod_small.
 pose proof(value_range k h);unfold hmodulus,wordModulus in *;lia.
Qed.
Lemma encoded_equality k (h j:handle k) : eqb(encode h)(encode j)=Z.eqb(value h)(value j).
Proof. unfold eqb;rewrite !encoded_unsigned;reflexivity. Qed.
Lemma encoded_level_equality u v : eqb(encode u)(encode v)=lHandleEq u v.
Proof. apply encoded_equality. Qed.
Lemma encoded_name_equality u v : eqb(encode u)(encode v)=nParentEq u v.
Proof. apply encoded_equality. Qed.
Lemma encoded_level_pair_equality a b : pairEq(levelPairWords a)(levelPairWords b)=lPairEq a b.
Proof. destruct a,b;unfold pairEq,levelPairWords,lPairEq;cbn[fst snd];rewrite !encoded_level_equality;reflexivity. Qed.
Lemma encoded_name_string_equality a b : nameStrEq(nameStrWords a)(nameStrWords b)=nStringKeyEq a b.
Proof. destruct a,b;unfold nameStrEq,nameStrWords,nStringKeyEq;cbn[fst snd];rewrite encoded_name_equality;reflexivity. Qed.

Lemma anonymous_table_projection tb : nameTableWords unit unit(fun x=>x)tb=tb.
Proof.
 destruct tb as[ns ds es];unfold nameTableWords,tableMap,mapEntries;cbn[nodes derived entries].
 rewrite !map_id;f_equal.
 induction es as[|[key h]rest IH];cbn[map fst snd];[reflexivity|now rewrite IH].
Qed.
Theorem anonymous_find_projection tb :
 find(fun _ _:unit=>true)(anonRows(nTablesWords tb))tt=nTableFind tb NAnonymous.
Proof. cbn[nTablesWords anonRows nTableFind];rewrite anonymous_table_projection;reflexivity. Qed.
Theorem anonymous_push_projection tb d h :
 nTablesWords(nTablePush tb NAnonymous d h)=pushNameRows(nTablesWords tb)NodeAnon d h.
Proof.
 unfold nTablePush,nTablesWords,pushNameRows;
 cbn[anonRows strRows numRows nAnons nStrs nNums].
 rewrite !anonymous_table_projection;reflexivity.
Qed.

Definition levelRowsFind (rows:levelTables) (v:levelNode) : option(handle LevelKind) :=
 match v with
 |NodeZero=>find(fun _ _:unit=>true)(zeroRows rows)tt
 |NodeSucc u=>find eqb(succRows rows)u
 |NodeMax u v=>find pairEq(maxRows rows)(u,v)
 |NodeIMax u v=>find pairEq(imaxRows rows)(u,v)
 |NodeParam n=>find eqb(paramRows rows)n
 end.
Theorem level_find_projection tb v :
 levelRowsFind(lTablesWords tb)(lNodeWords v)=lTableFind tb v.
Proof.
 destruct v as[|u|u v|u v|name];cbn[levelRowsFind lTablesWords lNodeWords lTableFind
  zeroRows succRows maxRows imaxRows paramRows];unfold levelTableWords.
 - apply(table_map_find unit unit(handle LevelKind)LDer word(fun x=>x)hpWord
    (fun _ _:unit=>true)(fun _ _:unit=>true)(lZeros tb)tt);reflexivity.
 - apply(table_map_find(handle LevelKind)word(handle LevelKind)LDer word
    (@encode LevelKind)hpWord lHandleEq eqb(lSuccs tb)u);exact encoded_level_equality.
 - apply(table_map_find(handle LevelKind*handle LevelKind)(word*word)(handle LevelKind)LDer word
    levelPairWords hpWord lPairEq pairEq(lMaxs tb)(u,v));exact encoded_level_pair_equality.
 - apply(table_map_find(handle LevelKind*handle LevelKind)(word*word)(handle LevelKind)LDer word
    levelPairWords hpWord lPairEq pairEq(lIMaxs tb)(u,v));exact encoded_level_pair_equality.
 - apply(table_map_find(handle NameKind)word(handle LevelKind)LDer word
    (@encode NameKind)hpWord nParentEq eqb(lParams tb)name);exact encoded_name_equality.
Qed.
Definition levelRowsSize (rows:levelTables) (v:levelNode) : nat := match v with
 |NodeZero=>List.length(nodes(zeroRows rows))
 |NodeSucc _=>List.length(nodes(succRows rows))
 |NodeMax _ _=>List.length(nodes(maxRows rows))
 |NodeIMax _ _=>List.length(nodes(imaxRows rows))
 |NodeParam _=>List.length(nodes(paramRows rows)) end.
Theorem level_size_projection tb v : levelRowsSize(lTablesWords tb)(lNodeWords v)=lTableSizeOf tb v.
Proof.
 destruct v;unfold levelRowsSize,lTablesWords,lNodeWords,lTableSizeOf,levelTableWords,tableMap;
 cbn[zeroRows succRows maxRows imaxRows paramRows nodes];rewrite map_length;reflexivity.
Qed.
Theorem level_push_projection tb v d h :
 lTablesWords(lTablePush tb v d h)=pushLevelRows(lTablesWords tb)(lNodeWords v)(hpWord d)h.
Proof.
 destruct v;unfold lTablePush,lTablesWords,lNodeWords,pushLevelRows;
 cbn[lZeros lSuccs lMaxs lIMaxs lParams
  zeroRows succRows maxRows imaxRows paramRows];unfold levelTableWords;f_equal;
 apply table_map_push.
 - reflexivity.
 - exact encoded_level_equality.
 - exact encoded_level_pair_equality.
 - exact encoded_level_pair_equality.
 - exact encoded_name_equality.
Qed.

Definition levelViewConstructor v := match v with
 |LZeroView=>CZero|LSuccView _=>CSucc|LMaxView _ _=>CMax
 |LIMaxView _ _=>CIMax|LParamView _=>CParam end.
Lemma level_schema_narrow v : wideRecords(constructorSchema(levelViewConstructor v))=false.
Proof. destruct v;reflexivity. Qed.
Lemma level_schema_tag v : HU(constructorTag(constructorSchema(levelViewConstructor v)))=lViewTag v.
Proof. destruct v;reflexivity. Qed.

(** Capacity is explicit: outside it source UInt32 addition can carry into
    the tag/tier bits. The raw typed push remains unguarded. *)
Theorem level_fresh_projection tb v tr : 0<=HU tr<2 ->
 Z.of_nat(lTableSizeOf tb v)<levelIndexCap ->
 decode(makeHandle(constructorSchema(levelViewConstructor v))(W(HU tr))
  (W(Z.of_nat(lTableSizeOf tb v))))=lFreshHandle tb v tr.
Proof.
 intros Tier Cap;unfold makeHandle;rewrite level_schema_narrow,level_schema_tag.
 assert(Tag:0<=lViewTag v<16)by(destruct v;cbn[lViewTag];lia).
 assert(Count:0<=Z.of_nat(lTableSizeOf tb v)<67108864)
  by(unfold levelIndexCap in Cap;pose proof(Nat2Z.is_nonneg(lTableSizeOf tb v));lia).
 assert(TW:U(W(HU tr))=HU tr)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 assert(GW:U(W(lViewTag v))=lViewTag v)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 assert(IW:U(W(Z.of_nat(lTableSizeOf tb v)))=Z.of_nat(lTableSizeOf tb v))
  by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 rewrite decode_narrow_word by(rewrite ?TW,?GW,?IW;lia).
 rewrite TW,GW,IW;reflexivity.
Qed.
Theorem anonymous_fresh_projection tb tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb NAnonymous)<nameIndexCap ->
 decode(makeHandle(constructorSchema CAnon)(W(HU tr))(W(Z.of_nat(nTableSizeOf tb NAnonymous))))=
 nFreshHandle tb NAnonymous tr.
Proof.
 intros Tier Cap.
 change(decode(narrowWord(W 0)(W(HU tr))(W(Z.of_nat(nTableSizeOf tb NAnonymous))))=
  nFreshHandle tb NAnonymous tr).
 assert(Count:0<=Z.of_nat(nTableSizeOf tb NAnonymous)<67108864)
  by(unfold nameIndexCap in Cap;pose proof(Nat2Z.is_nonneg(nTableSizeOf tb NAnonymous));lia).
 assert(TW:U(W(HU tr))=HU tr)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 assert(IW:U(W(Z.of_nat(nTableSizeOf tb NAnonymous)))=Z.of_nat(nTableSizeOf tb NAnonymous))
  by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 rewrite decode_narrow_word by(rewrite ?TW,?IW;try reflexivity;lia).
 rewrite TW,IW;reflexivity.
Qed.
Theorem level_fresh_word tb v tr : 0<=HU tr<2 ->
 Z.of_nat(lTableSizeOf tb v)<levelIndexCap ->
 makeHandle(constructorSchema(levelViewConstructor v))(W(HU tr))
  (W(Z.of_nat(lTableSizeOf tb v)))=encode(lFreshHandle tb v tr).
Proof.
 intros Tier Cap;rewrite <-(level_fresh_projection tb v tr Tier Cap).
 symmetry;apply encode_decode;apply schema_handle_fit;[apply constructor_schema_wf| |].
 - rewrite U_W,Z.mod_small;unfold wordModulus in *;lia.
 - unfold nodeCapacity;rewrite level_schema_narrow.
   rewrite U_W,Z.mod_small;unfold levelIndexCap,wordModulus in *;
    pose proof(Nat2Z.is_nonneg(lTableSizeOf tb v));lia.
Qed.
Theorem anonymous_fresh_word tb tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb NAnonymous)<nameIndexCap ->
 makeHandle(constructorSchema CAnon)(W(HU tr))(W(Z.of_nat(nTableSizeOf tb NAnonymous)))=
 encode(nFreshHandle tb NAnonymous tr).
Proof.
 intros Tier Cap;rewrite <-(anonymous_fresh_projection tb tr Tier Cap).
 symmetry;apply encode_decode;apply schema_handle_fit;[apply constructor_schema_wf| |].
 - rewrite U_W,Z.mod_small;unfold wordModulus in *;lia.
 - change(U(W(Z.of_nat(nTableSizeOf tb NAnonymous)))<67108864).
   rewrite U_W,Z.mod_small;unfold nameIndexCap,wordModulus in *;
    pose proof(Nat2Z.is_nonneg(nTableSizeOf tb NAnonymous));lia.
Qed.

End AguaLArenaTypedInternProjection.
Print Assumptions AguaLArenaTypedInternProjection.level_find_projection.
Print Assumptions AguaLArenaTypedInternProjection.level_push_projection.
Print Assumptions AguaLArenaTypedInternProjection.level_fresh_projection.
