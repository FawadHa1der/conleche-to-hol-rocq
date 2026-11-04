(* Raw pinned basis records, shared by canonical recognition and installation. *)
open Con_leche;;
let SOURCE_BASIS_DECLARATIONS = new_recursive_definition basis_kind_RECURSION
 `(source_basisDeclarations BasisEq=[eqCI;e_reflRaw;e_recRaw]) /\
  (source_basisDeclarations BasisNat=[n_natRaw;n_zeroRaw;n_succRaw;n_recRaw]) /\
  (source_basisDeclarations BasisEmpty=[emptyCI;z_emptyRec]) /\
  (source_basisDeclarations BasisFalse=[falseCI;z_falseRec]) /\
  (source_basisDeclarations BasisQuot=[q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw])`;;
let SOURCE_BASIS_NAMES = prove
 (`ci_name eqCI=eqName /\ ci_name e_reflRaw=eqReflName /\ ci_name e_recRaw=eqRecName /\
   ci_name n_natRaw=natName /\ ci_name n_zeroRaw=natZeroName /\ ci_name n_succRaw=natSuccName /\ ci_name n_recRaw=natRecName /\
   ci_name emptyCI=emptyName /\ ci_name z_emptyRec=emptyRecName /\ ci_name falseCI=falseName /\ ci_name z_falseRec=falseRecName /\
   ci_name q_raw=quotName /\ ci_name q_mkRaw=quotMkName /\ ci_name q_liftRaw=quotLiftName /\ ci_name q_indRaw=quotIndName /\ ci_name q_soundRaw=quotSoundName`,
  REWRITE_TAC[ci_name; eqCI; e_reflRaw; e_recRaw; n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; emptyCI; z_emptyRec; falseCI; z_falseRec;
    z_recRaw; q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw; toConstantVal; cv_name]);;
