import sys

sys.dont_write_bytecode = True

import check_height_bridge
import check_label_screen
import check_projected_pairs


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Checks require assertions. Disable Python optimization.")
    check_label_screen.main()
    check_projected_pairs.main()
    check_height_bridge.main()
