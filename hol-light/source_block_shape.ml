(* Exact BlockParts records and elementary telescope/list readers. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_canon;;
let SOURCE_OPTION_MAP = new_recursive_definition option_RECURSION
 `(!f:A -> B. source_optionMap f NONE=NONE) /\
  (!f:A -> B. !a. source_optionMap f(SOME a)=SOME(f a))`;;
let SOURCE_ZIP = new_recursive_definition list_RECURSION
 `(!ys:B list. source_zip ([]:A list) ys=[]) /\
  (!x:A. !xs:A list. !ys:B list. source_zip(CONS (x:A) xs)ys=match ys with [] -> [] | CONS y rest -> CONS(x,y)(source_zip xs rest))`;;
let SOURCE_FIND = new_recursive_definition list_RECURSION
 `(!p:A -> bool. source_find p []=NONE) /\
  (!p:A -> bool. !x xs. source_find p(CONS x xs)=if p x then SOME x else source_find p xs)`;;
let source_member_shape_INDUCT,source_member_shape_RECURSION = define_type
 "source_member_shape = SourceMemberShape constant_val num ((constant_val#num) list)";;
let SOURCE_MS_CVT = new_recursive_definition source_member_shape_RECURSION
 `!cv ni cs. source_ms_cvT(SourceMemberShape cv ni cs)=cv`;;
let SOURCE_MS_NIDX = new_recursive_definition source_member_shape_RECURSION
 `!cv ni cs. source_ms_nIdx(SourceMemberShape cv ni cs)=ni`;;
let SOURCE_MS_CTORS = new_recursive_definition source_member_shape_RECURSION
 `!cv ni cs. source_ms_ctors(SourceMemberShape cv ni cs)=cs`;;
let source_rec_shape_INDUCT,source_rec_shape_RECURSION = define_type
 "source_rec_shape = SourceRecShape constant_val num num num (kexpr list)";;
let SOURCE_RS_CVR = new_recursive_definition source_rec_shape_RECURSION
 `!cv rp mi tgt rhss. source_rs_cvR(SourceRecShape cv rp mi tgt rhss)=cv`;;
let SOURCE_RS_RP = new_recursive_definition source_rec_shape_RECURSION
 `!cv rp mi tgt rhss. source_rs_rP(SourceRecShape cv rp mi tgt rhss)=rp`;;
let SOURCE_RS_MI = new_recursive_definition source_rec_shape_RECURSION
 `!cv rp mi tgt rhss. source_rs_mI(SourceRecShape cv rp mi tgt rhss)=mi`;;
let SOURCE_RS_TGT = new_recursive_definition source_rec_shape_RECURSION
 `!cv rp mi tgt rhss. source_rs_tgt(SourceRecShape cv rp mi tgt rhss)=tgt`;;
let SOURCE_RS_RHSS = new_recursive_definition source_rec_shape_RECURSION
 `!cv rp mi tgt rhss. source_rs_rhss(SourceRecShape cv rp mi tgt rhss)=rhss`;;
let source_block_shape_INDUCT,source_block_shape_RECURSION = define_type
 "source_block_shape = SourceBlockShape (source_member_shape list) (source_rec_shape list) num kname klevel bool bool";;
let SOURCE_BS_MEMBERS = new_recursive_definition source_block_shape_RECURSION
 `!ms rs np elim sort large prop. source_bs_members(SourceBlockShape ms rs np elim sort large prop)=ms`;;
let SOURCE_BS_RECS = new_recursive_definition source_block_shape_RECURSION
 `!ms rs np elim sort large prop. source_bs_recs(SourceBlockShape ms rs np elim sort large prop)=rs`;;
let SOURCE_BS_NP = new_recursive_definition source_block_shape_RECURSION
 `!ms rs np elim sort large prop. source_bs_nP(SourceBlockShape ms rs np elim sort large prop)=np`;;
let SOURCE_BS_ELIM = new_recursive_definition source_block_shape_RECURSION
 `!ms rs np elim sort large prop. source_bs_elim(SourceBlockShape ms rs np elim sort large prop)=elim`;;
let SOURCE_BS_RESSORT = new_recursive_definition source_block_shape_RECURSION
 `!ms rs np elim sort large prop. source_bs_resSort(SourceBlockShape ms rs np elim sort large prop)=sort`;;
let SOURCE_BS_LARGE = new_recursive_definition source_block_shape_RECURSION
 `!ms rs np elim sort large prop. source_bs_large(SourceBlockShape ms rs np elim sort large prop)=large`;;
let SOURCE_BS_ISPROP = new_recursive_definition source_block_shape_RECURSION
 `!ms rs np elim sort large prop. source_bs_isProp(SourceBlockShape ms rs np elim sort large prop)=prop`;;
let SOURCE_BLOCK_DEFAULT_MEMBER = new_definition
 `source_defaultMember=SourceMemberShape(MK_constant_val NAnon [](EBVar 0))0 []`;;
let SOURCE_BLOCK_DEFAULT_REC = new_definition
 `source_defaultRec=SourceRecShape(MK_constant_val NAnon [](EBVar 0))0 0 0 []`;;
let SOURCE_NUM_CTORS_OF = new_recursive_definition list_RECURSION
 `(source_numCtorsOf []=0) /\ (!ms rest. source_numCtorsOf(CONS ms rest)=LENGTH(source_ms_ctors ms)+source_numCtorsOf rest)`;;
let SOURCE_BLOCK_K = new_definition `source_blockK p=LENGTH(source_bs_members p)`;;
let SOURCE_BLOCK_NUM_CTORS = new_definition `source_numCtors p=source_numCtorsOf(source_bs_members p)`;;
let SOURCE_BLOCK_MEMBER_NAMES = new_definition `source_memberNames p=MAP(\ms. cv_name(source_ms_cvT ms))(source_bs_members p)`;;
let SOURCE_BLOCK_NIDXS = new_definition `source_blockNIdxs p=MAP source_ms_nIdx(source_bs_members p)`;;
let SOURCE_BLOCK_LPS = new_definition
 `source_blockLps p=match source_bs_members p with [] -> [] | CONS ms rest -> cv_lparams(source_ms_cvT ms)`;;
let SOURCE_FLAT = new_recursive_definition list_RECURSION
 `(source_flat ([]:(A list)list)=[]) /\
  (!xs rest. source_flat(CONS (xs:A list) rest)=APPEND xs(source_flat rest))`;;
let SOURCE_BLOCK_ALL_CTORS = new_definition `source_allCtors p=source_flat(MAP source_ms_ctors(source_bs_members p))`;;
let SOURCE_BLOCK_REC_AT = new_definition
 `source_blockRecAt p r=if r<LENGTH(source_bs_recs p) then EL r(source_bs_recs p) else source_defaultRec`;;
let SOURCE_BLOCK_REC_TARGET = new_definition `source_recTgtAt p r=source_rs_tgt(source_blockRecAt p r)`;;
let SOURCE_BLOCK_RULE_PREFIX = new_definition `source_rulePrefixAt p r=source_rs_rP(source_blockRecAt p r)`;;
let SOURCE_BLOCK_MAJOR_INDEX = new_definition `source_majorIdxAt p r=source_rs_mI(source_blockRecAt p r)`;;
let SOURCE_BLOCK_WITH_SORT = new_definition
 `source_blockWithSort p s=SourceBlockShape(source_bs_members p)(source_bs_recs p)(source_bs_nP p)(source_bs_elim p)s
   (source_bs_large p)(uc_equiv s LZero=SOME T)`;;
let SOURCE_STRIP_PIS = new_recursive_definition num_RECURSION
 `(!e. source_stripPis 0 e=SOME([],e)) /\
  (!n e. source_stripPis(SUC n)e=match e with EForall A B -> source_optionMap(\q. (CONS A(FST q),SND q))(source_stripPis n B) | _ -> NONE)`;;
let SOURCE_PI_BINDERS = new_recursive_definition expr_RECURSION
 `(!i. source_piBinders(EBVar i)=([],EBVar i)) /\
  (!i ty. source_piBinders(EFVar i ty)=([],EFVar i ty)) /\
  (!u. source_piBinders(ESort u)=([],ESort u)) /\
  (!n us. source_piBinders(EConst n us)=([],EConst n us)) /\
  (!f a. source_piBinders(EApp f a)=([],EApp f a)) /\
  (!A b. source_piBinders(ELam A b)=([],ELam A b)) /\
  (!A B. source_piBinders(EForall A B)=(CONS A(FST(source_piBinders B)),SND(source_piBinders B))) /\
  (!A v b. source_piBinders(ELet A v b)=([],ELet A v b)) /\
  (!l. source_piBinders(ELit l)=([],ELit l)) /\
  (!sn i e. source_piBinders(EProj sn i e)=([],EProj sn i e))`;;
let SOURCE_MK_PIS = new_recursive_definition list_RECURSION
 `(!body. source_mkPis [] body=body) /\
  (!A As body. source_mkPis(CONS A As)body=EForall A(source_mkPis As body))`;;
let SOURCE_OPTION_MAP_SOME = prove
 (`!f:A -> B. !x y. source_optionMap f x=SOME y <=> ?a. x=SOME a /\ y=f a`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:A option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_FIND_SOME = prove
 (`!xs:A list. !p x. source_find p xs=SOME x ==> MEM x xs /\ p x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FIND;distinctness "option";MEM] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_STRIP_PIS_REBUILD = prove
 (`!n e bs body. source_stripPis n e=SOME(bs,body) ==> LENGTH bs=n /\ source_mkPis bs body=e`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRIP_PIS;injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) SUBST_ALL_TAC) THEN REWRITE_TAC[LENGTH;SOURCE_MK_PIS];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `LENGTH(FST(q:kexpr list#kexpr))=n /\ source_mkPis(FST q)(SND q)=a1` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`a1:kexpr`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`] (ASSUME
       `!e bs body. source_stripPis n e=SOME(bs,body) ==> LENGTH bs=n /\ source_mkPis bs body=e`)) THEN
      ASM_REWRITE_TAC[PAIR];
      RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[LENGTH;SOURCE_MK_PIS]]]);;
let SOURCE_PI_BINDERS_REBUILD = prove
 (`!e. source_mkPis(FST(source_piBinders e))(SND(source_piBinders e))=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;FST;SND;SOURCE_MK_PIS] THEN MESON_TAC[]);;
let SOURCE_BLOCK_SORT_FIELDS = prove
 (`!p s. source_bs_members(source_blockWithSort p s)=source_bs_members p /\
   source_bs_recs(source_blockWithSort p s)=source_bs_recs p /\ source_bs_nP(source_blockWithSort p s)=source_bs_nP p /\
   source_bs_elim(source_blockWithSort p s)=source_bs_elim p /\ source_bs_resSort(source_blockWithSort p s)=s /\
   source_bs_large(source_blockWithSort p s)=source_bs_large p /\
   (source_bs_isProp(source_blockWithSort p s) <=> uc_equiv s LZero=SOME T)`,
  REWRITE_TAC[SOURCE_BLOCK_WITH_SORT;SOURCE_BS_MEMBERS;SOURCE_BS_RECS;SOURCE_BS_NP;SOURCE_BS_ELIM;
    SOURCE_BS_RESSORT;SOURCE_BS_LARGE;SOURCE_BS_ISPROP]);;
let source_block_shape_theorems = [
 "SOURCE_OPTION_MAP_SOME",SOURCE_OPTION_MAP_SOME;
 "SOURCE_FIND_SOME",SOURCE_FIND_SOME;
 "SOURCE_STRIP_PIS_REBUILD",SOURCE_STRIP_PIS_REBUILD;
 "SOURCE_PI_BINDERS_REBUILD",SOURCE_PI_BINDERS_REBUILD;
 "SOURCE_BLOCK_SORT_FIELDS",SOURCE_BLOCK_SORT_FIELDS];;
let () = List.iter (fun (name,th)  ->  if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BLOCK SHAPE VERIFIED] %s\n%!" name) source_block_shape_theorems;;
