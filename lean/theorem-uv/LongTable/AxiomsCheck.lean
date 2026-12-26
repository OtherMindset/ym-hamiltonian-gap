import LongTable.SliceFinal
import LongTable.SU2Pos
import LongTable.KernelU1
import LongTable.ActionClass
import LongTable.LieU1
import LongTable.LieSU2
import LongTable.QuadBound
import LongTable.QuadMin
import LongTable.Curl2
import LongTable.Gauss
import LongTable.SLemma
import LongTable.Zpos
import LongTable.FreeBounds
import LongTable.Marginal
import LongTable.Slab
import LongTable.Cyc
import LongTable.DoublingA
import LongTable.DoublingB
import LongTable.DoublingC
import LongTable.SLGeneric
import LongTable.GaussU1
import LongTable.SU2Final
/- Final axiom check for the verified set. -/

#print axioms UVLean.TheoremUV_U1'
#print axioms UVLean.TheoremUV_SU2''
#print axioms UVLean.slice_rate_U1
#print axioms UVLean.slice_rate_SU2


#print axioms UVLean.Lat3.lieU1
#print axioms UVLean.Lat3.lieSU2
#print axioms UVLean.Lat3.Fch_gauge
#print axioms UVLean.Lat3.Dgood_gauge
#print axioms UVLean.Lat3.Phi_gauge
#print axioms UVLean.Lat3.Phi_transl
#print axioms UVLean.Lat3.Phi_identity
#print axioms UVLean.Lat3.dec_continuous
#print axioms UVLean.Lat3.dec_gauge
#print axioms UVLean.Lat3.dec_comp
#print axioms UVLean.Lat3.map_dec
#print axioms UVLean.Lat3.region_subcomplex
#print axioms UVLean.Lat3.Tst_inv
#print axioms UVLean.Lat3.Tst_gauge

#print axioms UVLean.Lat3.Phi_one
#print axioms UVLean.Lat3.Tst_zero
#print axioms UVLean.Lat3.idKernel_ok
#print axioms UVLean.QuadBound.quad_lower
#print axioms UVLean.QuadBound.quad_upper
#print axioms UVLean.Curl2.curlL_bound
#print axioms UVLean.Curl2.curlU_bound
#print axioms UVLean.Curl2.curlU_covariant
#print axioms UVLean.Curl2.curlU_quad_lower
#print axioms UVLean.Curl2.curlU_quad_upper
#print axioms UVLean.QuadMin.gr_zero_left
#print axioms UVLean.QuadMin.gr_S_left
#print axioms UVLean.QuadMin.gr_comm
#print axioms UVLean.QuadMin.gr_refl
#print axioms UVLean.QuadMin.gr_nonneg
#print axioms UVLean.QuadMin.gr_second_diff
#print axioms UVLean.QuadMin.gr_rowsum
#print axioms UVLean.QuadMin.gr_rowsum_le
#print axioms UVLean.QuadMin.fp_exists_unique
#print axioms UVLean.QuadMin.completed_square
#print axioms UVLean.QuadMin.Q_le_of_bdry
#print axioms UVLean.QuadMin.Qfun_reverse
#print axioms UVLean.QuadMin.Qmin_reverse
#print axioms UVLean.QuadMin.Tk_reverse
#print axioms UVLean.QuadMin.Qmin_series_bound
#print axioms UVLean.QuadMin.Qn_tendsto
#print axioms UVLean.QuadMin.Qfp_eq
#print axioms UVLean.QuadMin.phi_eq

#print axioms UVLean.Gauss.poisson
#print axioms UVLean.Gauss.gauss_u1
#print axioms UVLean.Gauss.U1_p_eq
#print axioms UVLean.Gauss.gauss_U1
#print axioms UVLean.SL.jensen_log
#print axioms UVLean.SL.log_diff_le
#print axioms UVLean.SL.telescope_partial
#print axioms UVLean.SL.partial_bound
#print axioms UVLean.SL.sl_of_doubling
#print axioms UVLean.SL.sum_le_sqrt
#print axioms UVLean.SL.avg_DD_le
#print axioms UVLean.SL.abs_doubling
#print axioms UVLean.SL.arith_final
#print axioms UVLean.Zm_pos
#print axioms UVLean.xf_bounds
#print axioms UVLean.Zfree_bounds
#print axioms UVLean.exists_pmin_pmax
#print axioms UVLean.SL.SL_of_doubling_Z
#print axioms UVLean.SL_of_doubling_gen
#print axioms UVLean.chain_marg
#print axioms UVLean.int_rhoA
#print axioms UVLean.int_rhoB
#print axioms UVLean.int_cprod_q0
#print axioms UVLean.Sact_lip
#print axioms UVLean.qf_gauss
#print axioms UVLean.slabB_eq_A
#print axioms UVLean.abs_fx_le
#print axioms UVLean.slab_num
#print axioms UVLean.num_chain
#print axioms UVLean.den_chain
#print axioms UVLean.DD_le_sqrtW
#print axioms UVLean.doubling_core
#print axioms UVLean.kappa_eq
#print axioms UVLean.SL_generic
#print axioms UVLean.Gauss.dist1_eq
#print axioms UVLean.Gauss.cont_dist1
#print axioms UVLean.Gauss.norm_sub_one_le_dist1
#print axioms UVLean.gdU1
#print axioms UVLean.SL_U1
#print axioms UVLean.Gauss.cont_dist2
#print axioms UVLean.Gauss.norm_sub_one_le_dist2
#print axioms UVLean.gdSU2
#print axioms UVLean.SL_SU2_of_gauss
#print axioms UVLean.GaussSU2Red.Nsum_eq
#print axioms UVLean.GaussSU2Red.Nsum_pos
#print axioms UVLean.GaussSU2Red.gauss_interior
#print axioms UVLean.GaussSU2Red.gaussSU2_of_NIneq
#print axioms UVLean.GaussSU2Red.hasSum_hh
#print axioms UVLean.GaussSU2Red.pair_A
#print axioms UVLean.GaussSU2Red.caseA
#print axioms UVLean.GaussSU2Red.hh_deriv_le
#print axioms UVLean.GaussSU2Red.pair_B
#print axioms UVLean.GaussSU2Red.tail_B
#print axioms UVLean.GaussSU2Red.caseB
#print axioms UVLean.GaussSU2Red.NIneq_true
#print axioms UVLean.GaussSU2_true
#print axioms UVLean.SL_SU2
